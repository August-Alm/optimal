exception Fan_budget

let build ~specialize ~resolve main =
  let numbers = Hashtbl.create 16 and pending = Queue.create () in
  let templates = Hashtbl.create 16 and candidates = Hashtbl.create 16 in
  let cached table make key = match Hashtbl.find_opt table key with
    | Some value -> value
    | None -> let value = make key in Hashtbl.add table key value; value in
  let fetch = cached templates resolve in
  let parameters = cached candidates (fun key -> Specialize.parameters ~fetch key (fetch key)) in
  let selected = Hashtbl.create 16 in
  let choose key actual =
    let args = List.filter_map (fun param -> match actual param.Specialize.position with
        | Some ((Specialize.Callback target as arg), adapter) when param.callback && (fetch target).Template.parameters <> [] ->
          Some ({ param with Specialize.adapter }, arg)
        | Some (((Constant _ | Product _) as arg), Specialize.Direct) when not param.callback -> Some (param, arg)
        | Some ((Partial target as arg), Direct) when param.callback && Specialize.uses_capture (fetch target) &&
          (match param.fans, param.calls with
          | [], [Pine.Slot _] -> true
          | _ :: _, calls -> List.for_all (function Pine.App _ -> true | _ -> false) calls
          | _ -> false) -> Some (param, arg)
        | Some ((Arithmetic _ as arg), Direct) when param.callback && param.fans <> [] &&
          List.for_all (function Pine.App _ -> true | _ -> false) param.calls -> Some (param, arg)
      | _ -> None) (parameters key) in
    if args = [] || Hashtbl.mem selected (key, args) then args
    else if Hashtbl.length selected >= 64 then []
    else (Hashtbl.add selected (key, args) (); args) in
  let next_fan = ref 0 in
  let intern target = match Hashtbl.find_opt numbers target with
    | Some index -> index
    | None ->
        let index = 1 + Hashtbl.length numbers in
        Hashtbl.add numbers target index;
        Queue.add target pending;
        index
  in
  let place owner args (template : Template.t) =
    let graph, fans, dependencies = if specialize then
      Specialize.instantiate ~choose ~owner args template
    else template.graph, template.fans, Array.map (fun key -> key, []) template.dependencies in
    let fan_base = !next_fan in
    if fans < 0 || fans > 4096 - fan_base then begin
      if specialize then raise Fan_budget;
      raise (Types.Error "PINE image exceeds 4096 duplication sites")
    end;
    next_fan := fan_base + fans;
    (owner, args), Instance.{ graph; references = Array.map intern dependencies; fan_base;
           arity = List.length template.parameters - List.length (List.filter (fun (_, value) -> not (Specialize.retained value)) args);
           dispatch = template.dispatch }
  in
  let definitions = ref [place None [] main] in
  while not (Queue.is_empty pending) do
    let key, args = Queue.take pending in
    definitions := place (Some key) args (fetch key) :: !definitions
  done;
  Array.of_list (List.rev !definitions)

let instances ~resolve main =
  let linked = try build ~specialize:true ~resolve main with
    | Fan_budget -> build ~specialize:false ~resolve main in
  Array.split linked