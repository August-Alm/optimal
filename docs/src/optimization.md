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

The check examines compiled wiring. A captured closure, an argument reached
through a fan, or a callback changed on a self-call doesn't meet the same
conditions. Specializations with the same callee, positions and targets
can be reused across erased type arguments. The linker caps variants at
64 per image and can retry without specialization if static labels run out.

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