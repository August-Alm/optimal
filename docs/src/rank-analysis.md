# Inferring ranks

The compiler needs an ordering, not a programmer-supplied annotation.
In `lib/erased/types.ml`, `Infer.fresh` assigns a rank variable to a type
node. `Ranks.le` records a directed edge from smaller to larger, with a
weight of zero for a weak inequality or one for a strict one:

\\[
u \\xrightarrow{w} v \\quad\\Longleftrightarrow\\quad r(v) \\ge r(u) + w.
\\]

Equality is two opposite zero-weight edges. For an arrow, the domain has
a weight-one edge to the arrow, and the codomain a weight-zero edge. Each
constructor field has a weight-zero edge to its enclosing data occurrence.
Unification connects the occurrences that must agree. This is why assigning
a single fixed rank to the type `int` would lose useful information.

## Captures become edges

`lib/erased/terms.ml` interleaves `Binder` and `Restrict` entries in the
checking context. Looking up a local variable walks back to its binder.
Every restriction crossed contributes an edge from its threshold to the
variable's type. Restrictions outside the binder do not apply to it.

For example, the rejected [shared helper](ranks.md) gives this subgraph:

```mermaid
flowchart LR
    X[Argument x] -->|1| F[Callback f]
    F -->|1| A[Helper apply]
    A -->|0 capture| X
```

Following the cycle would require `rank(x) >= rank(x) + 2`. Neither the
branch condition nor a choice of concrete fan labels can repair it.

`Analyze.group` first checks the erased source, then eliminates local
bindings and checks the residual group in a fresh inference state. An
unused initializer disappears; a single use is substituted with binder
indices adjusted; multiple uses preserve a shared binding. The final
constraint solve concerns this residual form. Folding comes later.

## Solving and exporting

`Ranks.solve` computes strongly connected components using the graph and
its transpose. Within a component every node can reach every other one.
All weights are nonnegative, so **one strict internal edge** implies an
impossible cycle. A component with only weak internal edges can share one
rank. Propagating the maximum incoming lower bound through the component
DAG gives a finite assignment when one exists.

The assignment for a definition in isolation is insufficient for separate
compilation. `Scheme.capture` retains the symbolic nodes, edges, exports
and obligations before completion and solving. Instantiation gives a client
fresh variables and relates them to its actual argument types. Two callers
need not impose identical ranks on a polymorphic definition.

Ranks justify the permitted sharing structure. They are **not fan labels**.
Two duplication sites can satisfy the same inequalities and still require
distinct identities during reduction.