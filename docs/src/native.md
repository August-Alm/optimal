# Native scalar compilation

Running `iterate` as a graph exposes every arithmetic step to the reducer.
Once the operands are scalars and both are demanded, an ordinary C loop
can perform those steps without constructing the intermediate graph.
The delicate question is when evaluating the operands eagerly is sound.

```mermaid
flowchart TD
    Link[Link and specialize] --> Emit[Emit polarized PINE image]
    Emit --> Group[Recursive components of linked graphs]
    Group --> Test{Scalar and demanded?}
    Test -->|No| Graph[Original graphs]
    Test -->|Yes| Wrapper[Graph wrappers]
    Test -->|Yes| Code[Scalar C functions]
    Graph --> Image[Fold residual image]
    Wrapper --> Image
    Image --> Fused[Check new fused functions]
    Fused -->|Eligible loops| Code
    Fused --> Regions[Fuse linear integer regions]
    Regions --> Final[Final PINE image]
    Final --> Host[Host C compiler]
    Regions --> Code
    Code --> Host
    PINE[Embedded PINE] --> Host
    Host --> Binary[Standalone executable]
```

## Reading a function from its graph

Consider an ordinary definition from the `Int` library:

```optml
def max (x: int) (y: int): int = if x > y then x else y
```

The client has no source for `max`. It has the signature `int -> int -> int`
and a graph. After the definition wrapper, two `LAM` nodes bind the arguments.
Following each binder through its fan gives two uses: one in the comparison
and one in the pair of alternatives. The `SWI` node selects the first
alternative on zero and the second on nonzero. Reading back the wires gives
`if y < x then x else y`: lowering reversed the operands of `>`, but we do
not need to recover the original spelling.

`Scalar.read_graph` indexes principal connections, including active pairs,
and traces the result back to its inputs. It recognizes a local binding as
a lambda applied to its initializer, and a direct call as an application
chain ending at a `REF`. A function must be recognized in full. Unrecognized
nodes, partial applications and indirect calls keep the function on the graph,
though individual arithmetic chains may still be extracted later.

The timing matters. Linking has already resolved library references and may
have replaced a callback with a known function. For example, `repeat[twice]`
in a native report denotes a specialized instance with `twice` fixed; its
signature lists only the remaining parameters. Folding has not yet rewritten
the binder and fan structures the reader relies on. All selection and C
compilation happen ahead of time, before PINE starts.

## Sharing a callback's argument

Link-time specialization can also help a function that stays on the graph.
Consider the matrix benchmark's `List.map (prod_escalar row) cols`. The
linker knows which function to call, but `row` is only known at run time.
Rather than share the partially applied function, a specialized `map` uses
its callback parameter for the row. The existing fans share that row between
`prod_escalar row col` and the recursive call. Different rows use the same
specialized definition. The row is still lazy.

This works for a named function applied to one dynamic data argument, and
for the equivalent `fun col => prod_escalar row col`. The consumer must
use the callback directly and pass it unchanged to recursive calls. The
linker can also follow a simple forwarding wrapper such as `List.mapi`.
The rule does not depend on list names. It skips an erased first argument,
function-valued captures and general closures with multiple captures.

The recursive result in `Cons (f x) (map f rest)` is already wired to the
tail field. PINE can expose the constructor before evaluating either field.
There is no pending operation to assemble the constructor after recursion
returns. Traversing the entire list to fill its tail eagerly would change
termination when a consumer only needs the head.

## Demand is part of correctness

```optml
def choose (flag: bool) (x: int): int = if flag then x else 0
```

All types are scalar, yet `choose false expensive` need never evaluate
`expensive`. If it diverges, a strict C call would change the program's
termination behavior. `Scalar.extract` normally requires every argument on every
path, possibly through another strict call. A skippable local initializer
must be provably terminating; the current test accepts call-free expressions.
Every member of a recursive group has to pass.

For a single function with a leading equality test against a literal, the
compiler can also prove demand at the call sites. In the Sudoku benchmark,
`count_candidates used digits` ignores `used` when `digits = 0`. Every
external call supplies `9`, so the first iteration always needs `used`.
The native loop can then compute `used / 4` even on the last iteration:
it is terminating arithmetic on values already available.

This specialization requires every external use of the linked instance to
be fully applied with a literal selecting a branch that demands all inputs.
Forwarding a parameter to the recursive call does not establish demand.
Recursive arguments must be call-free, since evaluating a skipped call
could diverge. If the proof fails, the original graph remains available.

Ordinary scalar workers are monomorphic, take one or more `int`, `bool` or
`float` arguments and return a scalar. The compiler visits strongly connected
components of the reachable call graph, callees first. A fully applied call
can target an already accepted function or another member of the current
component. If one member fails, none of that component's provisional native
calls are emitted. Callers can still use its original graphs.

## Scalar tuples

`Tuple_native` also accepts finite, nested products of those three types.
A type alias such as `type masks = int * int * int` qualifies. A named
datatype with one constructor and three integer fields does not. The compiler
records whether a definition uses named constructors or matches before the
graph loses that distinction.

```optml
def parts (x: int): int * int = (x + 1, x - 2)
def multiply (pair: int * int): int =
    let (a, b) = pair
    a * b
def combined (x: int): int = multiply (parts x)
```

The worker for `combined` computes `(x + 1) * (x - 2)` without allocating
the pair. At a graph boundary, `parts` instead returns an ordinary PINE pair
whose fields can be evaluated independently. If a branch chooses which
field to read, PINE can make that choice before entering a strict worker.
Matching a tuple must still demand its outer constructor, even when none of
its fields is needed.

For tuples, `Native` in `--report` therefore means that scalar work was
extracted, not that the whole function is strict. Composition is bounded
and works across acyclic calls. Unsupported matches, mutually recursive
tuple groups and some shared initializers stay on the graph.

## Read-only loops

A scalar-result worker can borrow a string for `String.length` and
`String.get`. Helpers such as `String.is_empty` can be expanded into the
worker. The bytes stay in PINE's buffer. Reads use byte offsets and return
zero outside the buffer, just like the graph operators.

For example, `Sudoku.choose_cell` scans a string of empty positions. Its
three mask tuples and the string do not change across tail calls. The
compiler expands the tuple helpers, calls native scalar workers directly
and compiles the recursive call as a jump. The changing position and
current best choice stay in the worker. The search still returns ordinary
algebraic data on the graph.

An invariant field is not necessarily demanded. PINE holds the inputs in
a graph frame and passes a marker outside the scalar range for each missing
value. When the worker first reads one, it returns the marker. PINE evaluates
that input, caches it in the frame and retries the pure worker from entry.
Forwarding a variable to the next iteration does not read it. This can
repeat part of a scan, but an unused field can diverge without blocking it.

This path accepts up to 64 flattened inputs. It requires invariant tuple
and string arguments, tail recursion, and safe scalar updates. A computed
update must already be available from a test on that path or be obtainable
by primitive arithmetic on available values. Other loops keep their graph
implementation.

PINE also handles a common graph branch directly. When the alternatives of
an `if` are already a plain pair, it wires the selected arm to the result
and erases the other. Otherwise it uses the ordinary selector.

## Crossing the boundary

In the [map example](performance.md), `map` still receives a graph-callable
`transform`. Once saturated, its wrapper enters native code. Calls from
`transform` to `iterate` stay native. Partial application remains graph work.
For more than two arguments, the graph boundary packs leading scalars into
a temporary buffer; direct native calls avoid this packing.

`bin/native.ml` emits tail transfers within a group as jumps with simultaneous
argument updates. Non-tail calls save continuations on a growable heap stack.
Integer results wrap to 60 bits and each floating result loses the low four
bits, matching PINE rather than retaining extra precision across a loop.
The host compiler links this code, the image and PINE. No installed OptML
runtime is needed to run the resulting executable.

## A second opportunity after fusion

In `benchmarks/optml/binary_trees.opt`, `make : int -> tree` produces a tree and
`check : tree -> int` consumes one. Neither signature permits a native call.
Full graph optimization can turn `check (make d)` into a single recursive
function. Its arguments are the consumer's remaining parameters followed by
the producer's inputs. Its result is the consumer's result. Here that gives
`check(make) : int -> int` in `--report`.

The compiler tracks the original signatures across graph renumbering. For
a surviving first-generation fusion it reads the entire residual body again,
accepting saturated self-calls and representing shared call-free arithmetic
such as `d - 1` by a local binding. All arguments must be demanded. Residual
constructors, matches, external graph calls and unverified signatures keep
the loop in PINE. No native tree representation is involved. `--fold unfold`
stops before this opportunity.

## Parallel counted reductions

The outer loop need not qualify as a native function for PINE to batch
its work. For example, each call to `f` below receives a different index:

```optml
def sum (d: float) (n: int) (acc: float): float =
    if n <= 0 then acc else sum d (n - 1) (acc + f d n)
```

The compiler recognizes unit countdowns to a literal limit, with `acc` as
the base case. The update can add or multiply by `f n`, `f d` or `f d n`
where `f` is a generated scalar function. The `f n` form needs no `d`
parameter. In binary trees, `f d` is the fused `check(make)` traversal.
PINE checks the counter before demanding a forwarded argument: forcing
`d` on a zero-iteration call could introduce divergence.

The caller and idle shared workers evaluate chunks of iterations. How the
results are combined depends on the accumulator:

- **Integers:** Both addition and multiplication wrap modulo $2^{60}$.
    Workers start with zero or one respectively and combine partial results
    in completion order. The initial accumulator is included exactly once.
- **Floats:** Rounding makes reassociation observable. Workers write mapped
    values to disjoint positions in a window of at most 4,096 results. The
    caller folds that window from the highest index down, rounding after
    every operation just as in a serial loop. The next window continues with
    that accumulator. Only the mapper runs in parallel.

Single-worker and private-heap runs use the scalar loop serially. Other
updates, such as `f n - acc`, keep their ordinary evaluation path.

This executes one native call per iteration. It neither hoists a repeated
call nor splits the recursion inside a single call.

## Extracting a region without losing sharing

```optml
def shared (n: int): int * int =
    let value = (n * 3 + 1) % 17
    (value + 2, value * 5)
```

The pair result rules out whole-function extraction. But the multiplication,
addition and remainder form a chain with one dynamic input and one output.
`Scalar.regions` can replace those three operators with one native operator.
The graph still decides when to supply `n` and how to distribute the result.

Why not compile each component of the pair independently? Both would then
compute the remainder. Instead, the pass follows only direct connections from
one operator's output to the next operator's principal port. It never follows
a fan into its consumers. In particular, if the fan were placed **before**
the remainder, the two operations before the fan and the single operation
after it would not qualify as a chain of three.

This second pass runs **after** the selected graph folding stage, so it does
not hide arithmetic from constant folding. It accepts chains of 3 to 64
integer arithmetic or comparison operators with literal right operands.
The lower bound avoids generating a function for every small adjustment;
the upper bound limits the size of generated expressions. Calls, switches
and additional dynamic inputs end a chain. Identical chains reuse one
compiled kernel, not one computed value. The native build summary counts
these kernels separately from whole functions.

## Calling library operators

Arithmetic, comparisons, conditionals and local scalar bindings can all
stay inside a native function. For example, this function uses `Float.pow`
with an integer exponent and `Float.powf` with a floating exponent:

```optml
import Float

def hypotenuse (x: float) (y: float): float =
    Float.powf (Float.pow x 2 + Float.pow y 2) 0.5

def main: float = hypotenuse 3.0 4.0
```

Pass `-l _build/default/stdlib/compiled/float.olib` and `--native --report`
to see the selection. Both execution modes print a floating result in
decimal. Native compilation uses the host `cc` with GNU C11 and pthreads.
`--fold`, `PINE_WORKERS` and `PINE_PROFILE` still apply to the graph.