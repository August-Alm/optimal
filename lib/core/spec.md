# Dependent Core

Core checks named terms before projecting them to [erased Core](../erased/spec.md).
The erased program must still pass ordinary type, visibility and rank checking.
An index cannot select a runtime representation or change the type parameter
list of a constructor result.

## Formation and conversion

The primitive types are `int`, `bool`, `string` and `unit`. String literals
are byte sequences. `++` checks two string operands and returns a string.
An `external` declaration elaborates to a definition with the registered
operand types and a native operation as its body. Checking that definition
against its declared signature prevents incompatible bindings.
The literal `()` has type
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
type arguments. Index syntax admits local variables, constructor trees and
fully applied calls to checked `@total` definitions. The expected sort
determines constructor lookup. Unannotated definitions have no conversion
rules, even when nonrecursive.

`@total` precedes a `def` group and covers every `and` member. Members must
be monomorphic functions with at least one relevant argument, with all inputs
and the result drawn from index sorts. Bodies use variables, constructors,
local lets, exhaustive matches and direct saturated calls to the group or
previously checked total functions. All intra-group calls must decrease in
one common argument position: the actual argument is a field obtained by
matching that parameter or one of its subterms. Local aliases preserve this
relation. The checker installs equations only after verifying the whole group.

Conversion normalizes calls using these equations. A match blocked on an
unknown index leaves the call unreduced until more information is available.
Stuck calls are not injective constructors: the checker neither inverts them
nor treats a blocked comparison as evidence that a branch is impossible.

Conversion compares products up to renaming, respects relevance and compares
data arguments and indices structurally. A relevant product whose codomain
does not depend on its binder is an ordinary arrow. Substitution uses fresh
binder identities. An unknown introduced for inference may be solved, but a
variable bound inside a product cannot escape through such a solution.

## Introduction and elimination

```text
type nat =
  | Zero : nat
  | Succ : nat -> nat

type vec<'a>(n:nat) =
  | Nil : vec<'a>(Zero)
  | Cons : {m:nat} -> 'a -> vec<'a>(m) -> vec<'a>(Succ m)
```

Index constructors take space-separated arguments in signatures and explicit
erased applications. Group nested applications, as in `vec<int>(Succ (Succ Zero))`
or `head<int>{Succ Zero}`. The older `Succ(n)` spelling is also accepted.

Constructor signatures consist of leading erased binders, ordinary arrow
domains and a result in the declared family with unchanged type parameters.
Each domain is one field, including a tuple or a parenthesized arrow. A
saturated constructor is a direct introduction. Missing fields elaborate to
fresh typed lambdas, subject to the ordinary erased rank checks.

`Cons<int>{m} x xs` checks `xs` at `vec<int>(m)`. Omitting `{m}` asks
the checker to infer it from the arguments and expected result. Constructor-local indices are not
fields. Function application substitutes its argument in the codomain.
Use `f{m}` for explicit erased instantiation; an ordinary application can
infer leading erased binders from its argument when that determines them.
A relevant argument needed in a type must be representable as an index term.

Each reference to a polymorphic definition without explicit type arguments
gets fresh type unknowns. Equality solves them structurally with an occurs
check. The expected result and later arguments can constrain an earlier
callback. An unannotated `fun x => body` uses the expected domain when
available, otherwise a fresh unknown. Let bindings are not generalized;
recursive references still use their group's own parameters. A solution
cannot export a local index through an outer unknown. Checking rejects
unsolved unknowns and fills in explicit instantiations and lambda domains
before erasure.

Module resolution validates the `bind` and `return` operations of `do M`.
Its `let!` and `match!` forms elaborate to ordinary `M.bind` applications
with continuations, using a fresh scrutinee binder for `match!`. `return`
calls `M.return`; `return!` introduces no operation. No computation form
survives into checked Core.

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
are rejected. A clash permits omission of that arm. Named arms occur in
declaration order. An optional final `| _ => body` covers all remaining
reachable constructors, including earlier omitted ones. The checker expands
it under each constructor's refinement without exposing any fields. A
redundant fallback is rejected. A lone unqualified wildcard discards the
scrutinee without forcing it. The same rules apply in `match!`.
`| Cons {m} x xs => body` names the local predecessor;
its scope ends at the arm. See [vectors.opt](../../examples/vectors.opt).

Tuple types `A * B * C` and terms `(a, b, c)` have the same flat arity,
at least two. Grouping a subtuple changes the type. Formation, conversion
and checking proceed componentwise. Patterns are names, wildcards or tuples
of patterns; named variables must be distinct within a pattern or arm.
Each tuple pattern demands the outer constructor and binds its fields lazily.
Nested tuple patterns introduce further eliminations. They do not permit
refutable constructor tests inside an arm.

## Records

`type person = { name: string; age: int }` introduces a nominal family with
one private constructor of type `string -> int -> person`. Labels are distinct
and ordered by declaration. Record families may have type parameters but no
index binders. A manifest signature must agree on labels, order and types;
an abstract signature exposes neither construction nor projection.

Checking `{ age = 42; name = "Ada" }` against `person` checks each field at
its declared type and emits the constructor in declaration order. Without an
expected type, the labels must identify exactly one visible record and it
must have no type parameters. `p.age` synthesizes the receiver type, then
elaborates to a one-arm match returning the corresponding field. This forces
the outer constructor but not the other fields. Both forms use ordinary data
rank and visibility checks after erasure.

## Projection

| Core | Erased Core |
| --- | --- |
| `F<T>(i)` | `F<erase(T)>` |
| `(x:A) -> B` | `erase(A) -> erase(B)` |
| `{x:A} -> B` | `erase(B)` |
| `fun {x:A} => body` | `erase(body)` |
| `f{i}` | `erase(f)` |
| `C<T>{i} x y` | `C<erase(T)> (erase(x)) (erase(y))` |
| `A * B * C` | Private three-field family applied to the erased component types |
| `(a, b, c)` | The family's single constructor applied to the erased fields |

There is one private family per tuple arity, canonical across compilation
units. Tuple elimination projects to an ordinary one-arm data match.

The other constructs project recursively. Index substitution leaves this
projection unchanged. Desugaring numbers only runtime binders and retains
every Scott handler position, supplying an internal impossible marker for
each excluded tag. The marker is not a source expression. Let elimination,
rank inference, sharing, graph specialization and folding see no indices.

Separate compilation exports named dependent value types and family rules
alongside erased signatures, rank schemes and templates. Module matching
checks dependent signatures before relocation; the linker needs no term
bodies or index evaluator.