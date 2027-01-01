# Optimizing interaction nets

The linker sees something neither library author could assume: a particular
callback wired to a particular recursive traversal. The graph reducer then
sees active pairs that only exist **after** those definitions are linked.
These are two distinct opportunities.

## Specialize a static argument

In `map transform xs`, suppose the recursive call forwards the function
unchanged at the same argument position. If every other use applies the
function, the linker can remove its binder, duplication tree and matching
applications. It wires the reference to `transform` directly into the body.
The result shares code, not one evaluation of `transform` across all inputs.

The check examines compiled wiring. An argument reached through a fan or
a callback changed on a self-call doesn't meet the same conditions.
For this rewrite the callback must be a direct reference to a definition with
a leading lambda. It can come from a different library than the traversal.
Specializations with the same callee, positions and targets
can be reused across erased type arguments. The linker caps variants at
64 per image and can retry without specialization if static labels run out.

The linker also follows a callback through a wrapper with one reference, either
directly or through `fun key _ => mapper key`. When `mapper` resolves to a
named function, the linker rebuilds that small adapter at the recursive
function's direct uses. This avoids pushing a fan through the mapper's body
on every iteration. An adapter capturing an arbitrary computation keeps its
original sharing. This changes the image, not the engine's reduction rules.

For `map (fun x => x * factor) xs`, the linker can replace each direct
callback application with a multiplication. The original function parameter
now carries `factor`. Its duplication tree shares the captured computation,
and an unused callback does not force it. This works for one primitive
`+`, `-`, `*`, `/`, remainder, equality or less-than operation with the
binder on the left. A literal right operand removes the parameter entirely.
More complex closures keep their original graph.

The same invariant-argument check also accepts a scalar literal or one
closed `PAIR` (possibly tagged) containing only numbers and padding. For
example, specializing `loop 7 n acc` when every back edge passes the first
parameter unchanged leaves `loop[7] n acc`. This can expose a countdown
loop to PINE or a constant `CASE` to graph folding. The linker also follows
same-position forwarding across reciprocal calls. It caches each variant
by its static values, not by the caller's node numbers.

Native extraction sees only the remaining arguments. For instance, a
function specialized on a fixed float can appear as `sum[0.25]` in the
native report. A dynamic capture retains the original function-typed
position for signature checking and stays on the graph path.

## Partially evaluate the linked graph

`--fold` selects a cumulative stopping point. Library builds retain templates
so these choices remain available to each client.

| Mode | Additional transformation |
| --- | --- |
| `off` | No graph folding. Linker specialization still runs. |
| `local` | Contract local pairs, propagate erasure, evaluate known switches and primitive operations. |
| `inline` | Copy small acyclic definitions and expose more local pairs. |
| `fans` | Commute fans through agents and cancel matching descendants. |
| `unfold` | Expand recursive calls when a literal lets the reducer select a branch. |
| `full` | Fuse eligible recursive producers and consumers, then retain the residual loop. This is the default. |

A call `repeat f 3` illustrates the distinction between inlining and
unfolding. The body is recursive, so acyclic inlining cannot remove the
call. Knowing the count may let the compiler select a branch several times
even though it cannot evaluate `f`. A residual application under a lambda
is a useful result; the compiler need not run the entire program.

Commutation can turn two nodes into four. An apparently productive sequence
of reductions can therefore increase image size. The compiler budgets
commutations and copied nodes, rejects excessive growth and can fall back
to an earlier stage when labels are exhausted. Compaction prunes unreachable
material and renumbers the remaining graph. To isolate a regression, compare
adjacent modes on the same source rather than attributing every change to
the final fusion pass.

## Limits on graph growth

`opam exec -- dune exec optimal -- --fold local examples/map.opt` stops
after local reduction. Later stages have the following limits in `Fold`:

| Stage | Budget |
| --- | --- |
| Inlining | At most 16 nodes per eligible body and 48 copied nodes per caller. |
| Fan commutation | At most 32 steps per definition, fewer for small graphs. Discard growth beyond eight nodes. |
| Unfolding | Try one recursive call at a time, up to 32 steps and 512 copied nodes per caller. Allow at most 64 extra residual nodes. |

## Fusing traversals

Consider `last_or z (map f (map g xs))` after callback specialization.
The producer feeds the last argument of a consumer that matches with `CASE`.
It can also feed an earlier argument, as in `sum (range n) acc`, when that
binder connects directly to the `CASE` producing the result. Fusion
pushes the consumer into each producer branch, leaving other arguments
dynamic. When the same pair recurs, the linker redirects it to a shared
residual loop. Repeating the rewrite can fuse the chain. A fan between
traversals breaks the direct connection the rewrite requires.

The producer must match its last argument or return an `if` result. The
pass requires direct self-recursion, considers at most 64 distinct pairs
and rejects a fused body larger than the two inputs together.

## Compacting suspended calls

Consider `f a b c` in the tail of a list. The tail might never be read,
but building the list cell normally allocates four `APP` nodes: one for
the definition's erased wrapper and one for each argument. Even when
PINE can skip the lambda binders at call time, it has already paid for
those applications.

PINE can instead store the suspended call in two nodes
inside a direct-entry template. The horizontal wire joins their principal
ports. The label on `PAIR` identifies `f`; the mark on `APP` distinguishes
this interaction from ordinary application. `r` is the destination of the
result, here the tail of the list cell.

```text
	PAIR[f] ----- APP[packed]
	 /   \         /   \
	a     b       c     r
```

Why is this legitimate? Suppose `f` expands, after its unused wrapper,
to `fun x => fun y => fun z => B`. Each ordinary `LAM`-`APP` interaction
connects one argument to its binder and exposes the next application.
After three interactions the wires join `a` to `x`, `b` to `y`, `c` to `z`,
and the result of `B` to `r`. The packed rule makes exactly those four
connections to a fresh instance of the same body. Any duplicators or
erasers at the binders are still there. No argument has to be evaluated,
and if nobody demands the tail, the body need never be instantiated.

For two arguments the second `PAIR` field is unused; for one, a `REF`
meets the marked `APP` directly. Packing requires a known definition,
an erased wrapper and an uninterrupted application for every binder.
Partial calls keep their ordinary representation.

Both parallel schedulers can read the callee and argument locations from
the packed call. In particular, a definition that performs I/O must not
look pure just because its `REF` has become a `PAIR` label. Copying a task
preserves the label and both nodes. Only when the strict-argument rule
needs to suspend the caller does PINE rebuild the application chain: the
rule stores its continuation in the erased wrapper. Rebuilding restores
the same argument wires and result destination without evaluating them.

## Inspecting structural readiness

Set `OPTIMAL_MODAL=1` when compiling with `--native` to print counts on
stderr for the final PINE image, before runtime call packing. Use
`OPTIMAL_MODAL=sites` for `modal-site DEFINITION NODE KIND CONDITION` rows.
Definition and node indices are zero-based; a conditional result lists
one-based arguments after the erased entry binder. Pair rows also show the
two immediate field shapes. This diagnostic does not change the program.

The compiler treats the leading argument binders as open inputs. A numeric
literal is ready, a pair needs both fields, and a duplicator forwards its
input condition to both outputs. A worklist propagates these facts; repeated
dependencies on one argument count once. A cycle without a seed, `ERA`
padding, buffers and pending computation are blocked in this model.
Blocked means no structural certificate **now**, not after evaluation.
Pair counts include control products, not just source data constructors.

`operands` reports joint readiness for binary integer operators and
comparisons, not readiness of the result. For operators with two slot
operands, the diagnostic also follows upstream edges within the template,
stopping at lambdas and references. `shared-cut` reports the combined
requirements of fans reached from both operands. `no-shared-fan` means
the walk found none. Neither establishes disjoint mutable storage, pending
work, scheduler admission or profitability. Runtime rewrites can create
other cuts. `PINE_MODAL` is a separate experimental runtime switch.

## Inferring demand

OptML is non-strict. An argument may be evaluated early when the compiler
can prove that a terminating call needs it. Consider:

```optml
def sum (d: int) (n: int) (acc: int): int =
	if n <= 0 then acc else sum d (n - 1) (acc + d)
```

The test needs `n`. The exit returns `acc`, and the recursive step passes
`acc + d` to the next iteration. Thus the final result needs `acc` even
though an iteration need not inspect it immediately. In contrast, `sum d 0 42`
returns `42` without evaluating `d`.

At image serialization `Pine.demands` starts with all candidate parameters,
then removes unsupported demands until the masks stabilize. A switch needs
its test and the intersection of its alternatives. Direct saturated calls
propagate demand through the corresponding actual arguments. Starting with
all candidates lets recursive and mutually recursive calls preserve a demand
that is discharged at an exit. A second pass starts with no numeric evidence
and propagates it from primitive operations. Recursive forwarding alone is
not evidence of a numeric representation. Only strict positions with such
evidence become scalar hints. Unknown calls and constructor fields supply
no proof. This analysis is independent of static rank checking.