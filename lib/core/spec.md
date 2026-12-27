# Dependent Core

Core checks named terms before projecting them to [erased Core](../erased/spec.md).
The erased program must still pass ordinary type, visibility and rank checking.
An index cannot select a runtime representation or change the type parameter
list of a constructor result.

## Formation and conversion

The primitive types are `int`, `bool` and `unit`. The literal `()` has type
`unit`. A `()` parameter in a definition or local binding expands to a
relevant binder of type `unit` with a fresh, inaccessible name. It introduces
an ordinary arrow and lambda, not an erased product. `base` is not a built-in
type of dependent Core.

Core extends ordinary arrows and parameterized data with two products and
indexed data families. A product binder scopes over its codomain only.
`(n:nat) -> B(n)` binds a runtime argument; `{n:nat} -> B(n)` binds an
erased argument. Only the former can be returned, scrutinized or otherwise
used as a runtime value. Both are in scope in types and index applications.

Family indices and erased binders range over unindexed data families without
type arguments. Index syntax consists of local variables and constructor
trees. The expected sort determines constructor lookup. There are no universes,
type-level programs, equality reflection or general proof irrelevance.
Ordinary definitions, including recursive ones, have no conversion rules.
There is no termination checker or totality claim.

Conversion compares products up to renaming, respects relevance and compares
data arguments and indices structurally. A relevant product whose codomain
does not depend on its binder is an ordinary arrow. Substitution uses fresh
binder identities. An unknown introduced for inference may be solved, but a
variable bound inside a product cannot escape through such a solution.

## Introduction and elimination

```text
type nat =
  | Zero
  | Succ of nat

type vec<'a>(n:nat) =
  | Nil : vec<'a>(Zero)
  | Cons (m:nat) : 'a * vec<'a>(m) -> vec<'a>(Succ(m))
```

`Cons<int>{m}(x, xs)` checks `xs` at `vec<int>(m)`. Omitting `{m}` asks
the checker to infer it from the fields. Constructor-local indices are not
fields. Function application substitutes its argument in the codomain.
Use `f{m}` for explicit erased instantiation; an ordinary application can
infer leading erased binders from its argument when that determines them.
A relevant argument needed in a type must be a variable or constructor tree.

Parsed Core uses `ty option term` for optional let and match annotations.
Checking elaborates it to `ty term` before erasure. A let without a type
synthesizes the type of its value; a supplied type is checked. A match uses
its annotation or the expected type from the enclosing expression. Without
either, the first reachable arm must synthesize a type that can be expressed
outside the arm. An empty match needs an annotation or an expected type.
Supply an explicit result when the arms need a dependent motive that cannot
be inferred from a single arm.

For each tag,
freshen its local indices and unify its result indices with the scrutinee's.
Matching a local of ordinary data type also relates that local to the tag
applied to the pattern fields. These equations apply only inside the arm.
Equal constructor heads decompose; distinct heads clash. Cyclic refinements
are rejected. A clash permits omission of that arm. All reachable arms must
occur in declaration order. `Cons {m} (x, xs)` names the local predecessor;
its scope ends at the arm. See [vectors.opt](../../examples/vectors.opt).

## Projection

| Core | Erased Core |
| --- | --- |
| `F<T>(i)` | `F<erase(T)>` |
| `(x:A) -> B` | `erase(A) -> erase(B)` |
| `{x:A} -> B` | `erase(B)` |
| `fun {x:A} => body` | `erase(body)` |
| `f{i}` | `erase(f)` |
| `C<T>{i}(fields)` | `C<erase(T)>(erase(fields))` |

The other constructs project recursively. Index substitution leaves this
projection unchanged. Desugaring numbers only runtime binders and retains
every Scott handler position, supplying an internal impossible marker for
each excluded tag. The marker is not a source expression. Let elimination,
rank inference, sharing, graph specialization and folding see no indices.

Separate compilation exports named dependent value types and family rules
alongside erased signatures, rank schemes and templates. Module matching
checks dependent signatures before relocation; the linker needs no term
bodies or index evaluator.