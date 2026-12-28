# Standard library

```sh
opam exec -- dune build @stdlib
opam exec -- dune exec optimal -- -l _build/default/stdlib/compiled/stdlib.olib client.opt client.sine
```

Use `import Stdlib` for qualified access (`Stdlib.List.map`) or add
`open Stdlib` for the short module names and aliases such as `list<'a>`.
The [umbrella interface](reference/stdlib.md) lists the re-exports. Direct
imports such as `import Io` also work with the corresponding artifact.

## Choosing an interface

- [List](reference/list.md) and [Vector](reference/vector.md) differ in what
  length information survives type checking. [Nat](reference/nat.md) supplies
  the constructors and total addition used in vector indices.
- [Option](reference/option.md) represents absence. [Result](reference/result.md)
  retains a failure reason. [Io](reference/io.md) sequences effects and
  handles errors inside the action.
- [String](reference/string.md) counts bytes. `get` returns zero out of bounds,
  while searches return `-1`. Check the length if NUL is meaningful.
- [Bool](reference/bool.md), [Int](reference/int.md) and [Float](reference/float.md)
  document parsing and conversions. `Float.compare` provides a total order
  for keys even though ordinary floating-point equality is false for NaN.
- Instantiate [Set](reference/set.md) and [Dict](reference/dictionary.md) with
  a module satisfying [Comparable](reference/comparable.md). Key identity is
  determined by comparison, not representation. Their underlying
  [Binary_tree](reference/binary_tree.md) also exposes sorted construction.

The following pages come from the public `.opti` files. The same Markdown
appears in editor hovers. A name such as `Dictionary.Dict.find` describes
the defining functor's interface; call `find` on an instance, not the functor.