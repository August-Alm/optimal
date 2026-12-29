# Standard library

```sh
opam exec -- dune build @stdlib
opam exec -- dune exec optimal -- -l _build/default/stdlib/compiled/stdlib.olib client.opt client.pine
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

## Building sequences

`List.unfold` lets the step decide when to stop. For example,
`List.unfold 3 (fun n => if n = 0 then None else Some (n, n - 1))`
produces `3`, `2`, `1`. `Vector.unfold n seed step` already knows the
length, so each step returns a pair directly. For a computed length,
bind `let n = Nat.of_int count` before passing `n` as a dependent argument.
Nonpositive counts become `Zero`.

Both collections use zero-based indices for `initialize`. On two elements
`x` and `y`, `foldl f seed` computes `f (f seed x) y`, while `foldr f seed`
computes `f x (f y seed)`. This program returns `42`:

```optml
import Stdlib
open Stdlib

def xs: list<int> = List.initialize 3 (fun i => i + 1)
def ys: vector<int>(Succ (Succ Zero)) = VCons 15 (VCons 21 VNil)

def main: int =
  let add = fun x y => x + y
  List.foldl add 0 xs + Vector.foldr add 0 ys
```

## Options and conversions

`do Option` stops at the first `None`. `do Result` keeps the reason for
failure in `Err`. In either module `map` transforms a success and `get_or`
supplies a fallback; `Result.map_error` transforms a failure.

```optml
import Stdlib
open Stdlib

def add (left: string) (right: string): option<int> =
  do Option
    let! x = Int.parse left
    let! y = Int.parse right
    return x + y

def main: int = Option.get_or 0 (add "20" "22")
```

Parsing consumes the whole string without trimming whitespace. `Int.parse`
checks the signed 60-bit range. `Bool.parse` accepts exactly `true` and
`false`. Unlike source literals, `Float.parse` permits a decimal comma
but no exponent. `Float.to_string` uses a dot for finite decimals and
preserves signed zero; its nonfinite outputs are not valid inputs to `parse`.

## Sets and dictionaries

`Set(Float)` and `Dict(Int)` are applications of functors. The argument's
`compare` must define a total order: negative, zero and positive results
mean less than, equal and greater than. `Float.compare` groups all NaNs
before non-NaNs and treats signed zeros as equal.

```optml
import Stdlib
open Stdlib
module Scores = Dict(Int)

def main: int =
  let scores = Scores.insert 2 10 (Scores.singleton 1 22)
  Scores.fold_map (fun key value => key * value) (fun x y => x + y) 0 scores
```

`fold_map` reduces the two subtrees independently in comparison order.
The combining operation must be associative with a two-sided identity,
but need not commute. Independence of the reductions does not guarantee
that PINE can transfer either subtree to another worker.

Updates preserve the old collection. Inserting an equal key replaces its
representative; in `from_list` the last equal key wins. Set union and
intersection instead keep the left representative.

The persistent trees cache subtree sizes, so `size` reads the root count.
Lookup and updates follow logarithmic paths. Above one descendant, a
subtree more than three times the size of its sibling triggers rebalancing.
`from_list` sorts and deduplicates in O(n log n) time, then builds the tree
in one ordered pass. Set operations merge ordered traversals in linear time.
These bounds count collection operations, not graph interactions.

## Module reference

The following pages come from the public `.opti` files. The same Markdown
appears in editor hovers. A name such as `Dictionary.Dict.find` describes
the defining functor's interface; call `find` on an instance, not the functor.