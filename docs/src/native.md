# Native scalar compilation

Running `iterate` as a graph exposes every arithmetic step to the reducer.
Once the operands are scalars and both are demanded, an ordinary C loop
can perform those steps without constructing the intermediate graph.
The delicate question is when evaluating the operands eagerly is sound.

```mermaid
flowchart TD
    Group[Checked erased group] --> Test{Scalar and demanded?}
    Test -->|No| Graph[Original bodies]
    Test -->|Yes| Wrapper[Graph wrappers]
    Test -->|Yes| Code[Scalar C functions]
    Graph --> Image[Linked and folded image]
    Wrapper --> Image
    Image --> Host[Host C compiler]
    Code --> Host
    SINE[Embedded SINE] --> Host
    Host --> Binary[Standalone executable]
```

## Demand is part of correctness

```optml
def choose (flag: bool) (x: int): int = if flag then x else 0
```

All types are scalar, yet `choose false expensive` need never evaluate
`expensive`. If it diverges, a strict C call would change the program's
termination behavior. `Scalar.specialize` requires every argument on every
path, possibly through another strict call. A skippable local initializer
must be provably terminating; the current test accepts call-free expressions.
Every member of a recursive group has to pass.

Selection occurs after checking types and ranks and before `Lower.template`.
Eligible functions are monomorphic, take one or more `int`, `bool` or `float`
arguments and return a scalar. Fully applied calls can target earlier eligible
functions or members of the same group. The compiler recognizes supported
imported `Float` wrappers by their operators, not by spelling alone.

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