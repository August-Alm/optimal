# Modules

## Implementation and interface

Put the following in `math.opt`:

```optml
def add (x: int) (y: int): int = x + y
def twice (x: int): int = add x x
```

The sibling `math.opti` determines what clients can name:

```optml
(** Adds the argument to itself, with 60-bit wraparound. *)
val twice: int -> int
```

An empty signature exports nothing. `type t` hides a representation;
a full type declaration exposes it. Place Markdown `(** ... *)` immediately
above a declaration for hover documentation. A blank line detaches the block.
Blank lines *inside* the comment separate paragraphs. Contiguous `//` lines
above a declaration and trailing `//` comments also supply documentation
for hovers and completion items.

Libraries require a matching `.opti` beside the **source**, even with a
different output directory or `--library NAME`. The outer `sig ... end`
is optional. A missing signature or an implementation that fails to satisfy
it is a compile error. Executable programs do not need signatures.

In `client.opt`, `import` brings a compiled module into scope. `open Math`
would also make `twice` available unqualified. Neither exposes `Math.add`.

```optml
import Math
def main: int = Math.twice 21
```

```sh
opam exec -- dune exec optimal -- math.opt math.olib
opam exec -- dune exec optimal -- -l math.olib client.opt client.pine
./PINE/pine client.pine
```

## Finding and exporting names

An `.olib` output selects library compilation. By default `math.opt` gives
the module name `Math`. For `import Math`, the compiler can find `math.olib`
beside the client, so `-l math.olib` above is optional. Use `-l` for files
elsewhere. It supplies an artifact without importing any names:

```sh
opam exec -- dune exec optimal -- --library stats -l math.olib stats.opt
opam exec -- dune exec optimal -- -l stats.olib -l math.olib report.opt
```

The order of `-l` arguments does not matter. Transitive dependencies can
also be found beside the importing artifact. Only imports and their
dependencies are recorded. Rebuild dependents after changing a library.

Qualified names work for types and constructors too: `Boxes.box<int>`,
`Boxes.Box<int> 21` or `Boxes.box.Box<int> 21`. Imports and opens are
lexical. To re-export a module, declare `module Alias = Math` in the
implementation and its public signature.

## Type aliases

An alias gives a type expression a shorter name. It does not introduce a
constructor or a new runtime representation. Use `*` for a tuple and `->`
for a function:

```optml
type masks = int * int * int
type combine<'a> = 'a -> 'a -> 'a

def fold (op: combine<int>) (units: masks): int =
  let (a, b, c) = units
  op a (op b c)
```

The right-hand side can use earlier aliases, repeat or reorder parameters,
and refer to declared indices. For example, with `Stdlib` open:

```optml
type pair<'a> = 'a * 'a
type readings = option<pair<int>>
type aligned<'a, 'b>(n: nat) = vector<'a>(n) * vector<'b>(n)
```

To make an alias public, include its definition in the signature. Direct
aliases such as `type list<'a> = List.t<'a>` that forward all parameters
and indices in order also preserve the original constructor visibility.

## Sealing and functors

```optml
signature Op = sig
  val step: int -> int
end

module Inc : Op = struct
  def one: int = 1
  def step (x: int): int = x + one
end

module Twice = functor (X: Op) => struct
  def run (x: int): int = X.step (X.step x)
end

module AddTwo = Twice(Inc)

def main: int = AddTwo.run 40
```

`Inc.one` is hidden by `Op`. Multiple functor arguments are curried: apply
`functor (X: S) (Y: T) => ...` as `F(A)(B)`. In signatures, write `->`
instead of `=>`. A public module alias such as `module Dict = Dictionary.Dict`
can re-export a functor without wrapping its operations.

To make the functor available to other programs, put `Op`, `Inc` and
`Twice` in `ops.opt`, omitting the client declarations. Write `ops.opti` as:

```optml
signature Op
module Inc : Op
module Twice : functor (X: Op) -> sig
  val run: int -> int
end
```

`signature Op` re-exports the named signature from the implementation.
After compiling `ops.olib`, a client can `import Ops` and define
`module AddTwo = Ops.Twice(Ops.Inc)`. Application relocates compiled
references and checks the argument's rank constraints.