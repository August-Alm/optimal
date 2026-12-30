let definition (instance : Instance.t) =
  let port = function
    | Pine.Ref index -> Pine.Ref instance.references.(index)
    | Dup (label, node) -> Dup (instance.fan_base + label, node)
    | Sup (label, node) -> Sup (instance.fan_base + label, node)
    | other -> other
  in
  let graph = instance.graph in
  Pine.{ root = port graph.root; slots = Array.map port graph.slots;
         redexes = List.map (fun (left, right) -> port left, port right) graph.redexes }

let image instances : Pine.image = Array.map definition instances