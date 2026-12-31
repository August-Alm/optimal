module Expressions = Hashtbl.Make (struct
  type t = Core.expr
  let equal = ( == )
  let hash = Hashtbl.hash
end)

module Identifiers = Hashtbl.Make (struct
  type t = string
  let equal = ( == )
  let hash = Hashtbl.hash
end)

type locations = {
  expressions : Information.span Expressions.t;
  identifiers : Information.span Identifiers.t;
  definitions : (string, Information.span) Hashtbl.t;
  mutable file : string;
}

let current = Domain.DLS.new_key (fun () -> None)
let active () = Domain.DLS.get current <> None

let with_file file run =
  let previous = Domain.DLS.get current in
  let state = { expressions = Expressions.create 128; identifiers = Identifiers.create 64;
                definitions = Hashtbl.create 32; file } in
  Domain.DLS.set current (Some state);
  Fun.protect ~finally:(fun () -> Domain.DLS.set current previous) run

let in_file file run = match Domain.DLS.get current with
  | None -> run ()
  | Some state ->
      let previous = state.file in
      state.file <- file;
      Fun.protect ~finally:(fun () -> state.file <- previous) run

let span first last =
  let location = Information.of_positions first last in
  match Domain.DLS.get current with
  | None -> location
  | Some state -> { location with file = state.file }

let mark first last expr =
  Option.iter (fun state -> if not (Expressions.mem state.expressions expr) then
    Expressions.add state.expressions expr (span first last)) (Domain.DLS.get current);
  expr

let remember name first last =
  Option.iter (fun state -> Hashtbl.replace state.definitions name (span first last)) (Domain.DLS.get current)

let identifier name first last = match Domain.DLS.get current with
  | None -> name
  | Some state ->
      let key = Bytes.to_string (Bytes.of_string name) in
      Identifiers.add state.identifiers key (span first last);
      key

let identifier_span name = Option.bind (Domain.DLS.get current) (fun state ->
  Identifiers.find_opt state.identifiers name)

let qualify name symbol =
  Option.iter (fun state -> Option.iter (fun location ->
    Hashtbl.replace state.definitions (Core.display_name symbol) location)
    (identifier_span name)) (Domain.DLS.get current)

let origin expr = Option.bind (Domain.DLS.get current) (fun state -> Expressions.find_opt state.expressions expr)

let transfer expr result =
  Option.iter (fun state -> Option.iter (fun location -> Expressions.replace state.expressions result location)
    (origin expr)) (Domain.DLS.get current);
  result

exception Resolution of string

let rank_cycle cycle =
  let open Types.Ranks in
  let rec split before = function
    | (_, _, _, Capture (use, restriction, names)) :: rest ->
        use, restriction, names, rest @ List.rev before
    | edge :: rest -> split (edge :: before) rest
    | [] -> assert false in
  let use, restriction, names, path = split [] cycle in
  let context, threshold, labels = match restriction with
    | Initializer (Some binding) ->
        "the initializer of `" ^ binding.spelling ^ "`", "`" ^ binding.spelling ^ "`",
        [binding.location, "shared local binding"]
    | Initializer None -> "a local initializer", "the local binding", []
    | Argument -> "a function argument", "the argument", []
    | Field -> "a constructor field", "the field", []
    | Conditional -> "an `if` branch", "the result of the `if`", []
    | Match -> "a `match` branch", "the result of the `match`", [] in
  let variable = "`" ^ use.spelling ^ "`" in
  let rec chain previous acc = function
    | [] -> Some acc
    | (_, _, _, Equality) :: rest -> chain previous acc rest
    | (src, dst, _, Domain) :: rest ->
        (match previous with
         | None -> chain (Some dst) acc rest
         | Some last ->
             let param = match List.assoc_opt src names with
               | Some _ as name -> name | None -> List.assoc_opt last names in
             match param with
             | Some name -> chain (Some dst) (name.spelling :: acc) rest
             | None -> None)
    | _ -> None in
  let conflict = match restriction, chain None [] path with
    | Initializer (Some binding), Some params ->
        let ranks = binding.spelling :: params @ [use.spelling] in
        let rank name = "rank(" ^ name ^ ")" in
        String.concat " > " (List.map rank ranks) ^ " >= " ^ rank binding.spelling
    | _ -> Printf.sprintf "The other constraints require %s to rank strictly above %s." threshold variable in
  let notes = ["A function must have a strictly higher rank than its argument.";
    Printf.sprintf "Capturing %s requires it to rank at least as high as %s." variable threshold;
    conflict] in
  let help = match restriction with
    | Initializer _ -> "try passing " ^ variable ^ " explicitly instead of capturing it in the shared binding"
    | _ -> "try moving the use of " ^ variable ^ " outside " ^ context in
  Information.fail ~code:"E0401" ~span:use.location ?definition:use.owner ~labels ~notes ~help
    (Printf.sprintf "strict rank cycle: %s is captured in %s" variable context)

let protect ?span ?definition ?(labels = []) ?(code = "E0300") run =
  if not (active ()) then run () else
  let enrich info =
    let info = match definition with Some name -> Information.within name info | None -> info in
    match span with Some location -> Information.locate location info | None -> info in
  Information.context enrich (fun () ->
    try run () with
    | Resolution message -> Information.fail ~code:"E0200" message
    | Types.Ranks.Cycle cycle -> rank_cycle cycle
    | Types.Error "strict rank cycle" ->
        Information.fail ~code:"E0401" ~labels
          ~notes:["A function must have a strictly higher rank than its argument.";
                  "The other constraints require the argument to rank at least as high as the function."]
          ~help:"check captured variables in higher-order arguments and shared local functions"
          "strict rank cycle: no finite ranks satisfy these constraints"
    | Types.Error "unbounded layout arguments" ->
        Information.fail ~code:"E0402" ~labels
          ~help:"keep type arguments from growing at each recursive occurrence of the data type"
          "recursive type arguments require unbounded layouts"
    | Types.Error message -> Information.fail ~code message)

let declaration name =
  Option.bind (Domain.DLS.get current) (fun state -> Hashtbl.find_opt state.definitions (Core.display_name name))

let definition name run =
  let name = Core.display_name name in
  protect ?span:(declaration name) ~definition:name run

let group (source : Core.checked_group) run = match source.members with
  | [] -> run ()
  | first :: others ->
      let labels = List.filter_map (fun (member : Core.ty Core.member) ->
        Option.map (fun location -> location, "in the same recursive group") (declaration member.name)) others in
      protect ?span:(declaration first.name) ~definition:(Core.display_name first.name) ~labels ~code:"E0400" run

let expression expr run = protect ?span:(origin expr) run

let check file run =
  try Ok (with_file file (fun () -> protect run)) with Information.Error reports -> Result.Error reports