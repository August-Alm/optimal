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

let protect ?span ?definition ?(labels = []) ?(code = "E0300") run =
  if not (active ()) then run () else
  let enrich info =
    let info = match definition with Some name -> Information.within name info | None -> info in
    match span with Some location -> Information.locate location info | None -> info in
  Information.context enrich (fun () ->
    try run () with
    | Resolution message -> Information.fail ~code:"E0200" message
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