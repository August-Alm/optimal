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
conditions. The callback must be a direct reference to a definition with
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
The producer feeds the last argument of a consumer that matches with `CASE`. Fusion
pushes the consumer into each producer branch, leaving other arguments
dynamic. When the same pair recurs, the linker redirects it to a shared
residual loop. Repeating the rewrite can fuse the chain. A fan between
traversals breaks the direct connection the rewrite requires.

The producer must match its last argument or return an `if` result. The
pass requires direct self-recursion, considers at most 64 distinct pairs
and rejects a fused body larger than the two inputs together.