# Dependent types

## Lists and vectors

`list<'a>` tells us what kind of elements a list contains. `vector<'a>(n)`
also tells us how many there are. The difference is in the result types of
the constructors. Both types are called `t` in their respective modules;
`Stdlib` exports the aliases `list` and `vector`.

Here is the definition in [List](reference/list.md):

```optml
type list<'a> =
  | Nil: list<'a>
  | Cons: 'a -> list<'a> -> list<'a>
```

Both `Nil` and `Cons` produce the same type, `list<'a>`. In particular, a
function receiving a `list<int>` cannot tell from the type whether the
list has a first element.

Now compare the definition in [Vector](reference/vector.md):

```optml
type vector<'a>(n: nat) =
  | VNil: vector<'a>(Zero)
  | VCons: {n: nat} -> 'a -> vector<'a>(n) -> vector<'a>(Succ n)
```

Here `'a` is a type parameter, but `n` is a **value** of type `nat`.
We call it the **index** of the vector. `VNil` produces a vector of length
`Zero`. Given a tail of length `n`, `VCons` produces a vector of length
`Succ n`. The braces bind the length of the tail without storing it as an
extra field. We can read the length straight off the construction:

```optml
VNil                     // vector<int>(Zero) in an integer context
VCons 2 VNil             // vector<int>(Succ Zero)
VCons 40 (VCons 2 VNil)  // vector<int>(Succ (Succ Zero))
```

## Dependent functions and erasure

A **dependent function** binds an argument whose value can occur in the
type of a later argument or in the result type. `Vector.replicate` is an
example of the latter:

```optml
// `replicate<'a>` has dependent type `(n: nat) -> 'a -> vector<'a>(n)`.
def replicate<'a> (n: nat) (value: 'a): vector<'a>(n) =
  match n with
  | Nat.Zero => VNil
  | Nat.Succ m => VCons{m} value (replicate m value)
```

For example, `Vector.replicate (Succ Zero) 7` has type
`vector<int>(Succ Zero)`. The argument `(n: nat)` does two jobs. It
determines the result type, and the function inspects it at runtime to
decide how many copies of `value` to construct. It **survives erasure**.

In `Vector.head`, the dependency is in the type of the next argument:

```optml
// `head<'a>` also has dependent type, but an erased dependent type,
// `{n: nat} vector<'a>(Succ n) -> 'a`.
def head<'a> {n: nat} (xs: vector<'a>(Succ n)): 'a =
  match xs with
  | VCons x _ => x
```

The length of `xs` must be `Succ n` for some `n`. No choice of `n` makes
`Succ n` equal to `Zero`, so `VNil` is impossible. Where `List.head` must
account for an empty list and returns an option, `Vector.head` returns an
element directly.

The predecessor `{n: nat}` is **erased**. The checker needs it to type
`xs`, but the running function needs only `xs`. In particular,
`Vector.head (Vector.replicate (Succ Zero) 7)` passes `Succ Zero` to
`replicate`, but passes no length to `head`.

## Computing with indices

What should the result type of `Vector.append` be? Given lengths `m` and
`n`, we want a vector of length `Nat.add m n`. To check the implementation,
the type checker needs to know how addition computes. Here is the definition
from [Nat](reference/nat.md):

```optml
@total
def add (left: nat) (right: nat): nat =
  match left with
  | Zero => right
  | Succ rest => Succ (add rest right)
```

With `@total`, the compiler checks that recursion descends structurally:
`rest` is a strict subterm of `Succ rest`. It records the verified equations
in the compiled library so that clients can reduce `Nat.add` in types
without access to the source.

Put `@total` on its own line before `def`. It covers the whole group,
including every `and` member. Calls within a recursive group must pass a
strict subterm in a common argument position. `total` itself remains an
ordinary identifier. An addition used only in a type costs nothing at
runtime; an ordinary call to `Nat.add` still computes a value.

Notice that `add` inspects its **first** argument. `Vector.append` matches
on the corresponding vector:

```optml
def append<'a> {m: nat} {n: nat} (xs: vector<'a>(m)) (ys: vector<'a>(n)): vector<'a>(Nat.add m n) =
  match xs with
  | VNil => ys
  | VCons{k} x rest => VCons x (append{k}{n} rest ys)
```

Each pattern tells the checker enough about `m` to reduce the result type:

- **`VNil`** fixes `m` to `Zero`. Since `Nat.add Zero n` reduces to `n`,
  `ys` already has the required type.
- **`VCons{k} x rest`** fixes `m` to `Succ k`. Now `Nat.add (Succ k) n`
  reduces to `Succ (Nat.add k n)`. The recursive call produces a vector
  of length `Nat.add k n`, and `VCons x` adds exactly the missing `Succ`.

Why not write `Nat.add n m` instead? In the empty branch we would need
`Nat.add n Zero` to reduce to `n`. With `n` unknown, the checker cannot
choose a branch of `add`. The two sums are mathematically equal, but the
defining equations alone do not make them interchangeable here.

## A client program

Save this client as `pair.opt`:

```optml
import Stdlib
open Stdlib

def pair: vector<int>(Nat.add (Succ Zero) (Succ Zero)) =
  Vector.append (VCons 40 VNil) (VCons 2 VNil)

def main: int = Vector.head pair + Vector.head (Vector.tail pair)
```

```sh
opam exec -- dune build @stdlib
opam exec -- dune exec optimal -- -l _build/default/stdlib/compiled/stdlib.olib pair.opt _build/pair.pine
./PINE/pine _build/pair.pine
```

The checker reduces `Nat.add (Succ Zero) (Succ Zero)` to `Succ (Succ Zero)`.
Taking one tail leaves a nonempty vector, so both calls to `Vector.head`
type-check. The program returns `42`.

Try replacing `Vector.tail pair` with `Vector.tail (Vector.tail pair)`.
The second call to `Vector.head` now fails at compile time: its argument
has length `Zero`.

For a separately compiled example with explicit arguments, build
`examples/vectors.opt` and its sibling signature:

```sh
opam exec -- dune exec optimal -- examples/vectors.opt _build/vectors.olib
```

Pass `-l _build/vectors.olib` when compiling this client. The `<int>`
supplies a type, `{Zero}` supplies the erased predecessor, and `(Succ Zero)`
supplies the runtime length:

```optml
import Vectors
open Vectors
def main: int = head<int>{Zero} (replicate<int> (Succ Zero) 42)
```