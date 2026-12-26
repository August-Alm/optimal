let instances ~resolve main =
  let numbers = Hashtbl.create 16 and pending = Queue.create () in
  let next_fan = ref 0 in
  let intern target = match Hashtbl.find_opt numbers target with
    | Some index -> index
    | None ->
        let index = 1 + Hashtbl.length numbers in
        Hashtbl.add numbers target index;
        Queue.add target pending;
        index
  in
  let place (template : Template.t) =
    let fan_base = !next_fan in
    if template.fans < 0 || template.fans > 4096 - fan_base then
      raise (Types.Error "SINE image exceeds 4096 duplication sites");
    next_fan := fan_base + template.fans;
    Instance.{ graph = template.graph; references = Array.map intern template.dependencies; fan_base }
  in
  let definitions = ref [place main] in
  while not (Queue.is_empty pending) do
    definitions := place (resolve (Queue.take pending)) :: !definitions
  done;
  Array.of_list (List.rev !definitions)