# On demand evaluation

How much of an infinite list do you need to compute its eleventh element?
In OptML you can ask for that element without specifying where the list
should end. Start with a direct definition of the Fibonacci sequence:

```optml
import Stdlib
open Stdlib

def fibs: list<int> =
    Cons 0 (Cons 1 (List.map2 Int.add fibs (List.tail fibs)))

def main: int =
    Option.get_or 0 (List.get 10 fibs)
```

The program prints `55`. `List.get` counts from zero, so index `10` is
the eleventh element. It returns `Some 55`, and `Option.get_or` extracts
the number. The fallback `0` would be used only for `None`.

## Following demand

`Cons` can expose a list cell without evaluating its head or its tail.
That is why the definition can start with `0` and `1` even though the
rest of the list refers to `fibs` itself. `List.map2` adds corresponding
elements of two lists, one shifted by a single position:

```text
fibs                0  1  1  2  3  5   8  13  21  ...
List.tail fibs      1  1  2  3  5  8  13  21  34  ...
                    --------------------------------
sum                 1  2  3  5  8 13  21  34  55  ...
```

Prepend `0` and `1` to the sum and you have `fibs` again. The first two
cells give the computation somewhere to start: to compute the element at
index `2`, the addition needs only the elements at indices `0` and `1`.
Every subsequent addition also refers to two earlier positions.

Now follow the computation from `main` in the opposite direction.
`List.get` needs to distinguish `Nil` from `Cons` at each position. At a
positive index it follows the tail and decrements the index, ignoring the
head. At zero it returns the head without inspecting the remaining tail.
This chain of constructors is called the *spine* of the list.

Inspecting the spine and computing the numbers are different demands.
To produce a `Cons`, `List.map2` needs to see a `Cons` from each input,
but it can leave the addition in the head unevaluated. Printing the
selected head finally demands the sum `21 + 34`. Those operands in turn
demand earlier sums. So `List.get` skips earlier heads, yet the Fibonacci
recurrence still needs their values. Nothing requires the twelfth element.

## How this compares with Haskell

A Haskell programmer might write the same definition like this:

```haskell
fibs :: [Integer]
fibs = 0 : 1 : zipWith (+) fibs (tail fibs)

main = print (fibs !! 10)
```

Both programs are **non-strict**: a function can return a result without
evaluating an argument it does not need. Neither program needs a special
stream type or an explicit request to delay the tail. The difference to
watch for is **what gets shared**.

In a typical Haskell implementation such as GHC, `fibs` is a single
top-level list. Both inputs to `zipWith` refer back to it. As a suspended
element is evaluated, its result replaces the suspended computation, so
another reference can reuse the value. This is *call by need*. The
definition ties a knot: the list being produced is also its own input.

OptML shares uses of a binding. For example, in `let x = expensive 42`
followed by `x + x`, both operands refer to the same computation. But the
two recursive references to `fibs` in this example are references to a
**definition**, not two wires to a single, cached list. OptML:s PINE runtime expands a
reference on demand, and separate expansions can repeat work.

For instance, computing the element at index `10` needs indices `9` and
`8`. Computing index `9` also needs index `8`. In Haskell those two
requests normally reach the same list cell. In OptML they can reach
separate copies of the computation. Repeating that pattern makes a lookup
at a large index expensive even though it demands only a finite prefix.

## Sharing the recursive argument

What if we name the input to `map2` just once? Replace only the definition
of `fibs`:

```optml
def fibs: list<int> =
  let fs = fibs
  Cons 0 (Cons 1 (List.map2 Int.add fs (List.tail fs)))
```

The original has two references to `fibs`. The rewrite has **one reference
to `fibs` and two uses of `fs`**. The compiler connects those uses to the
same input through a duplicator, or *fan*. The `let` does not force `fibs`
before producing the first `Cons`. It changes which computation the two
inputs share when they are demanded.

A function parameter gives us the same sharing:

```optml
def domino (fs: list<int>): list<int> =
  Cons 0 (Cons 1 (List.map2 Int.add fs (List.tail fs)))

def fibs: list<int> = domino fibs
```

Each call to `domino` receives one argument. Its two uses of `fs` share
that argument just as they do in the `let` version.

### How much work does this save?

These are PINE interaction counts from single-worker runs with default
compiler optimizations. Only the definition and the index vary.

| Definition | Index 20 | Index 100 |
| --- | ---: | ---: |
| Two recursive references | 449,122 | Not measured |
| `let fs = fibs` | 3,991 | 94,431 |
| `domino fibs` | 4,051 | 94,731 |

At index `20`, all three return `6765`. The `let` version uses less than
one hundredth of the original interactions. At index `100`, both shared
versions finish, but the result wraps because OptML's `int` is signed and
60 bits wide, unlike Haskell's arbitrary-precision `Integer`.

Why is there still so much work? Each expansion of `fibs` creates a **new**
binding for `fs`. The two inputs share within that expansion, but neither
points back to the list cell currently being built. To reach index `10`,
the outer `map2` must produce nine cells, for indices `2` through `10`.
Its shifted input needs index `9` of the next expansion, which in turn
requires eight `map2` cells, and so on.

For both shared versions the profiles show 20 expansions of `fibs` and
190 of `map2` at index `20`, then 100 and 4,950 respectively at index
`100`. The `map2` counts follow the triangular sum

\\[
(n-1) + (n-2) + \\cdots + 1 = \\frac{n(n-1)}{2}.
\\]

That explains the change from a branching, exponential computation to
quadratic work in this example. By contrast, the Haskell version normally
builds a single shared prefix, requiring only a linear number of list
cells and additions. Sharing an argument is not the same as tying the knot.

## Linear work with `unroll`

Can we get the same linear growth in OptML without tying a knot? To
produce the next Fibonacci number we need only two consecutive numbers.
Instead of passing a list to `map2`, pass those numbers to `unroll`:

```optml
def unroll (a: int) (b: int): list<int> =
  Cons a (unroll b (a + b))

def fibs: list<int> = unroll 0 1
```

`unroll a b` produces a list starting with `a` and `b`. Its tail starts
with `b` and `a + b`. Following the first few tails gives:

```text
unroll 0 1  =  Cons 0 (unroll 1 1)
unroll 1 1  =  Cons 1 (unroll 1 2)
unroll 1 2  =  Cons 1 (unroll 2 3)
unroll 2 3  =  Cons 2 (unroll 3 5)
```

The trace shows the sums as numbers for readability. The list is still
lazy: exposing a `Cons` does not force the addition in its tail. What
matters is that `b` is shared between the next head and the addition.
Each step introduces one new cell and one pending sum, without traversing
an earlier list. The work to look up index `n` is therefore linear in `n`.

With the same settings as before, PINE measured these interaction counts:

| Index | `unroll` interactions |
| ---: | ---: |
| 10 | 141 |
| 100 | 2,346 |
| 1,000 | 24,396 |

At index `100`, that is about 40 times fewer interactions than the
`let fs = fibs` version. Both return the same wrapped integer.

The Haskell and OptML programs now both need a linear number of list
cells and additions. Haskell's `zipWith` reuses cells of a single list;
`unroll` shares the intermediate numbers directly. This comparison counts
additions, not their cost as Haskell's `Integer` values grow.

To compare the definitions, start at index `10` or `20` and use the
[same commands as before](first-program.md#compile-and-run) with a copy of
`examples/fibonacci.opt`. Run `PINE_PROFILE=1 ./PINE/pine _build/first.pine -s`
to see both definition expansions and interaction counts. See
[Performance](performance.md) for how to read the profile.