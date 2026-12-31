let target owner group = match group with None -> owner | Some offset -> owner + 1 + offset

let assemble ?(io = false) ?native ~stage ~linked ~import ~export (program : Desugar.program) =
  let program = Let_elimination.program ~linked program in
  ignore (Terms.admit ~linked program.decls program.library program.main program.result);
  let decls = Array.of_list program.decls in
  let groups = Array.of_list program.library |> Array.map (fun group ->
    Array.of_list group.Terms.members) in
  let resolve owner group member =
    let index = target owner group in
    if index < Array.length groups then Template.Local (index, member)
    else Template.Export (import (index - Array.length groups) member)
  in
  let fetch = function
    | Template.Local (owner, member) ->
        Lower.template decls (resolve owner) groups.(owner).(member).body
    | Export name -> export name
  in
  let float_result = program.result = Types.Float in
  let main = Lower.template ~io ~float_result decls (resolve (-1)) program.main in
  let origins, instances = Link.instances ~resolve:fetch main in
  let image = Emit.image instances in
  Option.iter (fun (table, imports, report) ->
    let products = Tuple_native.create table image in
    Scalar.extract ?report ~products table imports origins instances image) native;
  let after_fusion = Option.map (fun (table, imports, report) ->
    Scalar.fused ?report table imports origins) native in
  let preserve = Option.map (fun (table, _, _) ->
    let plans = Scalar.reductions table image in
    fun key -> Option.is_some plans.(key)) native in
  let image = Fold.image ?after_fusion ?preserve stage instances image in
  match native with
  | None -> image
  | Some (table, _, _) -> Scalar.regions table image

let executable ?(stage = Fold.Full) program =
  let missing _ = raise (Types.Error "unknown import") in
  assemble ~stage ~linked:Terms.no_imports ~import:missing ~export:missing program

let client ?(stage = Fold.Full) ?loops ?report imports (source : Ast.program) =
  let unit_, _, selected, core, globals, entry =
    Package.build ~main:(source.result, source.main) "$client" imports source.items in
  let imports = Imports.create (unit_ :: selected.libraries) in
  Source.definition "main" (fun () ->
  let _, _, _, finish = Desugar.resolve imports.names imports.declarations [] in
  let result, main = Option.get entry in
  let io, main, result = match result with
    | Core.Data ("Io.t", [Unit]) ->
        let world = Core.Data ("Io.world", []) in
        let transition = Core.Arr (world, world) in
        if List.assoc_opt "Io.finish" globals <> Some ([], Core.Arr (result, transition)) then
          Desugar.fail "invalid Io entry point; rebuild the Io library";
        true, Core.App (Name ("Io.finish", []), main), transition
    | Data ("Io.t", _) -> Desugar.fail "IO main must have type Io.t<unit>"
    | _ -> false, main, result in
  let main = Checking.expression core globals [] main result in
  let program = finish main result in
  Option.iter (fun emit -> emit "main" source.result (Some (if io then "IO entry point" else "entry point"))) report;
  let native = Option.map (fun table -> table, imports, report) loops in
  assemble ~io ?native ~stage ~linked:(Imports.linked imports) ~import:(Imports.name imports)
    ~export:(Imports.export imports) program)
