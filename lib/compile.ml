type entry = Main | Member of int * int

let executable (program : Desugar.program) : Sine.image =
  let program = Let_elimination.program program in
  ignore (Terms.admit program.decls program.library program.main program.result);
  let decls = Array.of_list program.decls in
  let groups = Array.of_list program.library |> Array.map (fun group ->
    Array.of_list group.Terms.members) in
  let numbers = Hashtbl.create 16 and pending = Queue.create () in
  let intern entry =
    match Hashtbl.find_opt numbers entry with
    | Some number -> number
    | None ->
        let number = Hashtbl.length numbers in
        Hashtbl.add numbers entry number;
        Queue.add entry pending;
        number
  in
  let resolve owner group member =
    let index =
      match group with None -> owner | Some offset -> owner + 1 + offset in
    intern (Member (index, member))
  in
  let next_label = ref 0 in
  let fresh_label () =
    let label = !next_label in
    if label >= 4096 then
      raise (Types.Error "SINE image exceeds 4096 duplication sites");
    incr next_label;
    label
  in
  ignore (intern Main);
  let definitions = ref [] in
  while not (Queue.is_empty pending) do
    let net = Sine.Net.create ~fresh_label in
    let definition = match Queue.take pending with
      | Main -> Lower.definition net decls (resolve (-1)) program.main
      | Member (owner, member) ->
          Lower.definition net decls (resolve owner) groups.(owner).(member).body
    in
    definitions := definition :: !definitions
  done;
  Array.of_list (List.rev !definitions)
