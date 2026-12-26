let definition (instance : Instance.t) =
  let port = function
    | Sine.Ref index -> Sine.Ref instance.references.(index)
    | Dup (label, node) -> Dup (instance.fan_base + label, node)
    | other -> other
  in
  let graph = instance.graph in
  Sine.{ root = port graph.root; slots = Array.map port graph.slots;
         redexes = List.map (fun (left, right) -> port left, port right) graph.redexes }

let image instances : Sine.image = Array.map definition instances