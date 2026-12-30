# Polarized interaction combinators

Consider `(fun x => x) 42`. On paper we substitute `42` for `x`. In a
**sharing graph**, the compiler has already connected the binder to the
occurrence of `x`. Substitution takes two local connections, however large
the body is. Even if there are two occurrences, we can start with a single
graph for the argument.

## Ports and polarity

After erasure and [rank analysis](rank-analysis.md), `Lower.definition`
translates an OptML Core expression into a net of *agents*. Each has one
**principal port**, drawn as a solid dot. The four binary agents of the
lambda fragment also have two ordered **auxiliary ports**. A wire joins
exactly two ports. It never forks.

PINE (Polarized Interaction Net Engine) connects a positive port to a
negative port. Signs describe interfaces, not evaluation order. In particular
a binder supplies a variable but is not an independent result to evaluate.

| Agent | Principal | First | Second |
|---|---|---|---|
| `LAM` | + function | + binder | - body |
| `APP` | - function | - argument | + result |
| `DUP` | - shared input | + first use | + second use |
| `SUP` | + superposition | - first alternative | - second alternative |

Think of a positive port as supplying something and a negative port as
requiring it. `LAM` and `APP` are duals: reversing all three signs takes
one row to the other. So are the two **fans**, `DUP` (duplicator) and
`SUP` (superposition). Two principals joined together form an **active
pair**. We can rewrite the pair without knowing what lies beyond its wires.

## From erased terms to wires

Every recursive call in `lib/lower.ml` receives a *target*, the negative
port where the surrounding expression needs the result. The compiler
chooses each agent's orientation when it builds the graph.

- **Variable `x`.** Record the target with the binder of `x`. There is no
	variable lookup node at runtime.
- **Abstraction `fun x => body`.** Connect a `LAM` principal to the target.
	Translate `body` into the second auxiliary, collecting the uses of `x`.
	Connect the first auxiliary to those uses as described below.
- **Application `f arg`.** Connect the second auxiliary of an `APP` to the
	target. Translate `f` into its principal and `arg` into its first auxiliary.
- **Binding `let x = value` followed by `body`.** A binding that survives
	earlier passes is wired as `(fun x => body) value`.

For the identity function, the body is the only use of the binder. Its
two auxiliary ports therefore meet each other. Application brings the
`LAM` and `APP` principals together:

![The binder loops back to the body. Removing LAM and APP connects 42 to the caller.](sharing-identity.svg)

**Beta reduction** removes both agents and joins corresponding auxiliaries:
argument to binder, body to caller. Trace the loop and `42` reaches the
caller directly. For `fun x => fun y => x`, the wire instead runs from the
outer binder to the inner body. That wire represents the capture.

## Sharing a binding

`Net.distribute` handles three cases. A binder with no uses meets an
eraser (`ERA`). One use needs only a wire. For two or more uses, a `DUP`
serves the first use on one output and distributes to the rest on the
other. Three uses therefore need two duplicators, each with its own label.

![The constant function discards its argument. The doubling function feeds both operands of addition through a fan.](sharing-binders.svg)

Apply the second function to `expensive 42`. After beta reduction, a single
argument graph meets the duplicator. The two uses share the work of
revealing its value. But what if the value is itself a function, and the
two uses apply it to *different* arguments? This is why we need `SUP`.

## When fans meet

Consider `(fun f => f (f 42)) (fun x => x)`. The two occurrences of `f`
share one identity function. Its `LAM` meets the `DUP` for `f`. We need
two lambda interfaces, but each must route its own argument to its own
result. Follow the upper row from left to right:

![Top: DUP i crosses LAM, leaving SUP i at the binder and DUP i at the body. Bottom: SUP j crosses DUP i when their identities differ.](sic-commutation.svg)

The two `LAM` copies at `b1` and `b2` each have a binder and a body. Their
binders feed a `SUP` at `a1`; their bodies are supplied by a `DUP` at `a2`.
Both fans keep identity `i`. The identity function connected `a1` directly
to `a2`, so these two fans now meet.

**Matching identities annihilate.** The second row below joins first to
first and second to second. Each binder is now connected to the body of
its own lambda. Two ordinary beta steps return `42`. A superposition keeps
the contexts apart until the matching fan reconnects them.

![LAM and APP, then SUP i and DUP i, reconnect corresponding auxiliaries. Two erasers vanish.](sic-annihilation.svg)

**Different identities commute.** Return to the bottom row of the first
diagram. A `SUP` with identity `j` meets a `DUP` with identity `i`.
When `i` and `j` differ, connecting the ports directly would confuse two
independent sharing decisions. Instead we get two copies of each fan.
Each copy keeps its original identity. The crossing wires do not join.

The subscripts denote **full identities**, not just static labels written
in a template. Separate expansions of the same definition get fresh
identities. Copies produced by commutation retain them. Neither labels
nor identities are the ranks inferred by the compiler.

### The general square

For each auxiliary of the first agent put a copy of the second agent on its
old wire, and conversely. Give each copy's principal the sign of the
auxiliary it replaces, preserving its family and fan identity. Connect the
copies in a square: auxiliary `j` of copy `i` on one side meets auxiliary
`i` of copy `j` on the other. The same recipe covers `APP` meeting `SUP`:
two applications, a `DUP` on the argument and a `SUP` on the result.

Represent signs by 1 and -1. For an agent family A let `a[i]` be the
sign of auxiliary `i` relative to its principal. The factors are `(1,-1)`
for lambda/application and `(-1,-1)` for fans and pairs. Suppose the two
principals have signs `s` and `-s`. The new internal edge at `(i,j)` has
endpoint signs `s*a[i]*b[j]` and `-s*b[j]*a[i]`, which are opposite.
External signs are unchanged by construction.

### Discarding a connection

![Erasing a lambda or duplicator leaves an eraser on each auxiliary wire.](sic-erasure.svg)

`ERA` can terminate a port of either sign. Against a binary agent it
propagates to both auxiliaries, independently of the label. Against another
eraser it vanishes. This local rule does not require the evaluator to
traverse an entire unused argument just to discard it.

## Products and pattern matching

To understand the semantics, start with **Scott encoding**. It
represents a value as a function accepting one handler per constructor, in
declaration order. For lists, the following equations describe the wiring:

```text
Nil                   = fun nil cons => nil
Cons x xs             = fun nil cons => cons x xs
match xs with ...     = xs nil_handler (fun x rest => cons_body)
```

The `Cons` handler gets the original tail, not the result of a recursive
fold. PINE preserves this behavior without building a chain of lambdas and
applications for each value.

`Lower.tree` splits the ordered fields at half their length, rounding down
on the left. For example, a five-tuple becomes
`PAIR(PAIR(a,b), PAIR(c,PAIR(d,e)))`. A tuple, record or other single
constructor needs no tag. For a sum, the outer `PAIR` carries the constructor
number, starting at one. Missing fields are padded with `ERA`, so `Nil` is
`PAIR₁(ERA,ERA)` and `Cons x xs` is `PAIR₂(x,xs)`.

```text
		 x        xs                 PAIR(nil_handler, cons_handler)
			\      /                               |
			 PAIR₂ ============== CASE₂ ----------+
															|
														result
```

The principal ports meet on the double line. The subscript on `CASE` counts
alternatives. The tag on `PAIR` chooses a leaf of the balanced handler tree.
The reducer erases the unused siblings, removes the tag and applies the
selected handler to the payload. A matching tree of `SELECT` nodes connects
its fields to their uses. When these nodes are visible, PINE performs the
whole sequence in one reduction step. A fan can hide part of the tree;
in that case ordinary graph interactions finish the work.

Why keep `CASE` for a tuple with only one possible handler? In
`match p with | (_, _) => 42`, the result must wait for the outer pair
even though neither field is demanded. `SELECT` has only two field wires.
`CASE` has a separate result wire, so returning the constant still depends
on exposing `p`. A known pair can be matched at compile time.

## Values, operators and references

| Agent | Interface and rule |
| --- | --- |
| `NUM`, `BUF` | Positive leaves for 60-bit payloads and immutable bytes. `DUP` supplies both uses, retaining a buffer reference when needed. |
| `REF` | A positive reference to a definition. Demand expands a fresh instance, keeping recursive templates finite. |
| `OPR` | Like `APP` in polarity: left operand at the principal, right at the first auxiliary, result at the second. Arithmetic requires both operands. |
| `PAIR`, `SELECT` | Structural duals with signs `+ - -` and `- + +`. They annihilate by joining corresponding auxiliaries. |
| `CASE` | Signs `- - +`: scrutinee, handler tree, result. Selects a handler without forcing the fields. |
| `TOK` | A positive world token threads the order of [foreign calls](ffi.md) through `PUSH` and `CALL`. |

A switch (`SWI`) is an operator that demands only its test. Its first
auxiliary receives a `PAIR` of branches: `else` for zero, `then` for nonzero.
A `SELECT` routes the chosen branch to the result and erases the other.
The switch uses the same untagged product as a two-tuple.

For example, consider one insertion-sort step:

```optml
| Cons z zs =>
	if y <= z then Cons y (Cons z zs)
	else Cons z (insert y zs)
```

The tail `zs` occurs twice, but only one use can run. For algebraic data
bound immediately outside a choice, used once in every arm and never in
the test, lowering can give each arm a parameter and apply the selected
arm to `zs` once. In a match the extra parameters follow the fields. This
avoids a fan travelling through the list for an alternative that cannot run.

Next, [Graph templates and linking](linking.md) explains how these graphs
are stored and assembled. [PINE runtime](pine.md) describes how the engine
finds the next interaction and reclaims discarded graphs.