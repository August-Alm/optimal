# Native scalar compilation

Running `iterate` as a graph exposes every arithmetic step to the reducer.
Once the operands are scalars and both are demanded, an ordinary C loop
can perform those steps without constructing the intermediate graph.
The delicate question is when evaluating the operands eagerly is sound.

```mermaid
flowchart TD
    Link[Link and specialize] --> Group[Recursive components of linked graphs]
    Group --> Test{Scalar and demanded?}
    Test -->|No| Graph[Original graphs]
    Test -->|Yes| Wrapper[Graph wrappers]
    Test -->|Yes| Code[Scalar C functions]
    Graph --> Image[Fold residual image]
    Wrapper --> Image
    Image --> Host[Host C compiler]
    Code --> Host
    SINE[Embedded SINE] --> Host
    Host --> Binary[Standalone executable]
```

## Reading a function from its graph

Consider an ordinary definition from the `Int` library:

```optml
def max (x: int) (y: int): int = if x > y then x else y
```

The client has no source for `max`. It has the signature `int -> int -> int`
and a graph. After the definition wrapper, two `CON` nodes bind the arguments.
Following each binder through its fan gives two uses: one in the comparison
and one in the pair of alternatives. The `SWI` node selects the first
alternative on zero and the second on nonzero. Reading back the wires gives
`if y < x then x else y`: lowering reversed the operands of `>`, but we do
not need to recover the original spelling.

`Scalar.read_graph` indexes principal connections, including active pairs,
and traces the result back to its inputs. It recognizes a local binding as
a lambda applied to its initializer, and a direct call as an application
chain ending at a `REF`. A function must be recognized in full. Unrecognized
nodes, partial applications and indirect calls keep it on the graph.

The timing matters. Linking has already resolved library references and may
have replaced a callback with a known function. For example, `repeat[twice]`
in a native report denotes a specialized instance with `twice` fixed; its
signature lists only the remaining parameters. Folding has not yet rewritten
the binder and fan structures the reader relies on. All selection and C
compilation happen ahead of time, before SINE starts.

## Demand is part of correctness

```optml
def choose (flag: bool) (x: int): int = if flag then x else 0
```

All types are scalar, yet `choose false expensive` need never evaluate
`expensive`. If it diverges, a strict C call would change the program's
termination behavior. `Scalar.extract` requires every argument on every
path, possibly through another strict call. A skippable local initializer
must be provably terminating; the current test accepts call-free expressions.
Every member of a recursive group has to pass.

Eligible functions are monomorphic, take one or more `int`, `bool` or `float`
arguments and return a scalar. The compiler visits strongly connected
components of the reachable call graph, callees first. A fully applied call
can target an already accepted function or another member of the current
component. If one member fails, none of that component's provisional native
calls are emitted. Callers can still use its original graphs.

## Crossing the boundary

In the [map example](performance.md), `map` still receives a graph-callable
`transform`. Once saturated, its wrapper enters native code. Calls from
`transform` to `iterate` stay native. Partial application remains graph work.
For more than two arguments, the graph boundary packs leading scalars into
a temporary buffer; direct native calls avoid this packing.

`bin/native.ml` emits tail transfers within a group as jumps with simultaneous
argument updates. Non-tail calls save continuations on a growable heap stack.
Integer results wrap to 60 bits and each floating result loses the low four
bits, matching SINE rather than retaining extra precision across a loop.
The host compiler links this code, the image and SINE. No installed OptML
runtime is needed to run the resulting executable.

## Calling library operators

Arithmetic, comparisons, conditionals and local scalar bindings can all
stay inside a native function. For example, this function uses `Float.pow`
with an integer exponent and `Float.pown` with a floating exponent:

```optml
import Float

def hypotenuse (x: float) (y: float): float =
    Float.pown (Float.pow x 2 + Float.pow y 2) 0.5

def main: float = hypotenuse 3.0 4.0
```

Pass `-l _build/default/stdlib/compiled/float.olib` and `--native --report`
to see the selection. Both execution modes print a floating result in
decimal. Native compilation uses the host `cc` with GNU C11 and pthreads.
`--fold`, `SINE_WORKERS` and `SINE_PROFILE` still apply to the graph.