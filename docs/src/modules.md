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

In `client.opt`, `import` brings a compiled module into scope. `open Math`
would also make `twice` available unqualified. Neither exposes `Math.add`.

```optml
import Math
def main: int = Math.twice 21
```

```sh
opam exec -- dune exec optimal -- math.opt math.olib
opam exec -- dune exec optimal -- -l math.olib client.opt client.sine
./SINE/sine client.sine
```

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