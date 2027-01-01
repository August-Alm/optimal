# Correctness of shared readback

The compiler translates a ranked functional language to lambda terms, then
introduces sharing at repeated variable occurrences. The main result,
[`StackRoute.correct`](Optimal/StackOrder.lean), says that the token
machine on this **initial shared term** reads back the Scott encoding of every
finite value observed by the source evaluator.

Two questions drive the proof. Can sharing send the token back to the wrong
occurrence of a variable? And does the answer read from the shared term agree
with source evaluation? The first question already arises in the pure lambda
fragment. Data constructors give us a way to state the second precisely.

## The pure lambda fragment

Start with variables, abstraction, application and `let`. The source uses
de Bruijn indices. In named notation the compiler preserves the first three
forms and translates `let x = u in t` to `(λx. t) u`. Type annotations guide
source checking; the target machine does not consult source ranks.

### Ranks and visibility

[Source.lean](Optimal/Source.lean) separates the types written by the
programmer from their ranked instances. `Admits` asks for the existence of a
consistent ranking, not for a particular inference algorithm. A base type can
have any natural rank. For a function, the rule is

$$
r(A \to B) = \max(r(A)+1, r(B)) + e, \qquad e \ge 0.
$$

Thus a function is strictly above its parameter and at least as high as its
result. The extra rank can be chosen independently at each arrow.

`Checks` starts in outer mode. A lambda or `let` introduced there binds a
**global** variable. Entering an argument or the value of a `let` switches to
**local** mode. When checking an argument of rank $k$, `restrict` hides all
local variables of rank less than $k$. Globals stay visible. A variable hidden
at an outer boundary does not become visible again inside a smaller argument.

For example, consider `f (λy. x)` with `x : A` and `y : B`. If `x` is local,
the argument can capture it only when $r(A) \ge r(B \to A)$. Since the reverse
inequality always holds, equality is required. This is possible when
$r(B) < r(A)$ and the arrow has no extra rank. A global `x` is exempt from
this visibility test.

### Why returns must be ordered

[Sharing.lean](Optimal/Sharing.lean) gives each repeated occurrence a
path through labelled fans. The [token machine](Optimal/Token.lean)
uses a stack per label to retrace these choices. The proof also uses a
[pointer machine](Optimal/Pointer.lean) that names occurrences directly.
When it leaves a variable, it records the occurrence. Returning through that
binder must request the newest outstanding occurrence **of that binder**.
Outstanding visits to other binders may interleave.

`OrderedReturns` excludes a failed history check on every readback query,
including probes with extra questions and queries that restart at the root
to inspect a child. It does not assume the program has evaluated to a value.

The proof tracks just one binder at a time:

1. A first conflict would identify two distinct occurrences of a binder
   inside an argument. [StackTree.lean](Optimal/StackTree.lean) shows
   that it suffices to give a query plan for each such binder.
2. [StackRoute.lean](Optimal/StackRoute.lean) projects history onto
   that binder's stack. A route strictly above its rank leaves the stack
   unchanged. At equal rank the route can run forward again on a new stack,
   but its reverse need not work on an arbitrary stack.
3. Looking up a parameter records a new occurrence, retraces the route to
   the function, then enters the supplied argument. The strict domain
   inequality makes that reversal safe. [StackEnv.lean](Optimal/StackEnv.lean)
   connects the permitted changes of history to `restrict`.
4. [StackSource.lean](Optimal/StackSource.lean) proves the lambda and
   application rules, including queries that enter a lambda without supplying
   an argument. [StackValue.lean](Optimal/StackValue.lean) turns the
   resulting semantic interpretation into query plans.

The consequence for a closed, admitted, successfully compiled expression is
`StackRoute.admittedOrdered`. This applies even to a function result. There
is no claim here that the source evaluator reifies arbitrary functions as
finite values.

## Adding algebraic data

A ranked data type refers to a slot in a finite table. Each slot records a
family, its type arguments, its rank and a row of field types per constructor.
Fields can refer back to the same slot or to other slots, so recursive and
mutually recursive layouts need no infinite type expansion.

Two additional bounds connect the data rules to the lambda argument:

* **Storage:** every field has rank at most that of the data. Each field
  expression is checked like an argument at its own rank.
* **Elimination:** a match result has rank at most that of its scrutinee.
  Each branch restricts its outer context at the result rank, then adds the
  pattern variables as locals.

[SourceScott.lean](Optimal/SourceScott.lean) compiles a constructor
with fields $x_1,\ldots,x_m$ and tag $i$ among $n$ alternatives to a function
that selects one handler:

$$
\lambda x_1\ldots x_m.\;\lambda h_1\ldots h_n.\;h_i\,x_1\ldots x_m.
$$

The compiler applies this function to the field expressions. A match applies
the compiled scrutinee to one handler per branch. Each handler abstracts over
the pattern variables in its row.

**Equal ranks matter here.** A recursive field may have exactly the rank of
its container. [StackMatch.lean](Optimal/StackMatch.lean) proves that
dispatch follows the scrutinee to its constructor and retraces that very run,
restoring the branch's starting stack. A later pattern lookup pushes its own
occurrence and replays the scrutinee **forward**. Lowering the route to the
field rank before replay gives precisely the history agreement needed by the
stored field. No strict decrease through recursive fields is necessary.

The relation [`StackRoute.Holds`](Optimal/StackValue.lean) interprets functions and
data together. It recurses on rank for function inputs and uses an inductive
layer for results and fields. This also handles function-valued fields.

## From evaluation to readback

[SourceEval.lean](Optimal/SourceEval.lean) defines an independent
call-by-name evaluator. `force` returns a closure or a constructor with delayed
fields. `observe` recursively forces a finite constructor tree. `Evaluates`
means that some evaluation fuel suffices; compiler fuel is independent.

Unfolding `Correct`, the theorem states that for every admitted program,
every observed `value` and every successful compilation to `term`,

```lean
∃ expected, encode decls value = some expected ∧ ReadsBack (share term) expected
```

The final proof in [StackOrder.lean](Optimal/StackOrder.lean) combines
three results:

1. `fundamental` interprets the checking derivation alongside compilation.
   `checked` extracts both closedness and ordered returns from that one proof.
2. [`Recursive.adequate`](Optimal/Recursive.lean) constructs a beta
   reduction of the shared term whose erasure is the encoded source value.
3. [`graph_value`](Optimal/ScottSound.lean) establishes readback for
   the encoded tree and transports it back along the reduction using
   [beta simulation](Optimal/BetaStep.lean) and
   [pointer soundness](Optimal/PointerSound.lean). Ordered returns
   justify the step from explicit occurrences to the token's fan stacks.

The reduction is evidence in the proof. The readback conclusion concerns
`share term` itself, not just its reduct.

Library references are checked against ranked instances and compiled by
following references to older groups. Recursive **data** is supported;
`compile` returns `none` on a recursive **definition** reference (`recur`).
The theorem assumes successful compilation and finite observation. It does
not prove termination, opaque linking or correctness of a graph rewrite
strategy.

## Recursive definitions

The results in `Optimal.Source.Unfold` use fresh finite copies of definition
groups. They do not add a source restriction. In particular, a group can
call itself or another member at its current type parameters. Ordinary
imports can still instantiate older groups independently.

[`tower lib frontier depth`](Optimal/Layers.lean) copies the library
`depth` times, then appends `frontier`. Each call in a copy goes to the
next copy. A same-group call becomes an ordinary reference forwarding the
group's parameters. Main is unchanged. With `frontier = []`, a call beyond
the last copy fails lookup if forced. An unused call does not block source
evaluation.

**Exact source observations.** For every admitted program,
[`finiteObservation`](Optimal/Finite.lean) proves

```lean
Evaluates lib main value ↔ ∃ depth, Evaluates (tower lib [] depth) main value
```

Any successful depth suffices. Appending definitions preserves the same
successful evaluation, including evaluations of captured closures and
delayed fields. Conversely, every finite recursive observation eventually
succeeds with *any* frontier. [`agreement`](Optimal/Layers.lean)
gives two-way agreement at the same evaluator fuel once depth reaches
[`budget fuel`](Optimal/Unfold.lean). This conservative bound reserves
work for both finding a closure and running its body. It is not an instruction
to materialize that many copies.

**Shared readback.** The Scott compiler visits even unused branches. A
missing reference can therefore block compilation after evaluation succeeds.
[Two theorems](Optimal/Finite.lean) give actual compilation, ordered
returns and readback of the encoded value for sufficiently large compiler fuel:

* `prefixCorrect`: once evaluation succeeds with an empty frontier, any
   acyclic frontier making that particular expansion pass checking works at
   the same depth. Evaluation with a supplied default alone is not this test.
* `recursiveCorrect`: if an acyclic frontier supplies all ranked exports of
   the original library (`Covers`), every sufficiently deep expansion works
   for each finite recursive observation. The original ranking is preserved.

**Why coverage is a hypothesis.** [`noUniversalFrontier`](Optimal/Frontier.lean)
proves a counterexample. With only a unit layout, let `loop : base = loop`
and evaluate `let unused : base = loop in Unit`. This returns `Unit` at fuel
two. No acyclic library can supply that base export under the same table:
interpret base as false, unit as true and arrows as implication. Every
acyclic export validates this interpretation. Thus requiring a closed typed
default for every export would exclude terminating programs.

This obstruction concerns the completion method. It does not show that
recursion itself needs restricting.

## Blocked target references

[Blocked.lean](Optimal/Blocked.lean) works directly on terms with
sharing paths. A free de Bruijn variable names a library port: at binder
depth `d`, index `d + key` requests `key`. The ordinary token machine
already distinguishes a free exit from a root answer. `Blocked.walk`
reports `need key saved spent` at that exit, retaining the state **before**
crossing the port. An exhausted step budget and a stuck machine are separate
outcomes.

`Blocked.link` substitutes open bodies, shifting their free indices past
local binders. `Blocked.drive` supplies one requested key at a time at all
its current occurrences, then resumes at the saved address. Inserted bodies
can request the same key again. A separate link budget bounds even a chain
of references that takes no ordinary token steps. This is a functional
model: it rebuilds the term on each link, not an in-place graph update.

* `resume` proves that the skipped steps reach exactly the saved state on
   every later extension. `driven` proves that a successful single query
   agrees with ordinary `run` on the resulting graph at the original fuel.
* `correct` and `Extension.preserves` prove that an existing `ReadsBack`
   derivation survives arbitrary further linking. A successful root query
   cannot have crossed a free port. `prefixRun` also preserves all shorter
   stack prefixes, so linking cannot change the minimal lambda count. This
   argument applies recursively to every child query.

`Blocked.link` retains supplied sharing paths. Its replay proof also works
for `Blocked.Plug`, which permits a different capture-avoiding replacement
at each free occurrence. The open compiler uses this more general result.

## Open compilation

[`OpenScott.compile`](Optimal/OpenScott.lean) compiles a definition
without following its calls. A port identifies an absolute group and member;
`key_injective` rules out collisions. A recursive call uses the current
group. A reference uses `resolveGroup`. The port index includes lexical
depth, including the field binders of a Scott handler. Out-of-scope local
variables and recursive calls outside a group fail compilation.

`definitions` compiles a group given its assigned position. `library`
assembles the resulting unshared fragments. `prepare` shares main and
records its next unused label. `drive` takes this graph, a token state,
the compiled library, and separate link and step budgets. When a key is
demanded, every current occurrence of that key gets a separately shared
copy. Calls inside the new copies remain open. Missing definitions fail
only on demand. The resulting graph and its counter can be reused for
the next query. This model still traverses the graph on each link.

[`Fresh.allocate`](Optimal/Fresh.lean) preserves the invariant that
each label belongs to at most one binder and no binder owns a label at or
above the counter. This counts binders, not occurrences: the two sides of
a fan must share a label. `expandErase` proves that ignoring fan paths
gives exactly ordinary capture-avoiding linking.

`OpenScott.query` proves `Distinct` and `Apart` on the resulting graph,
exact replay by the ordinary token machine at the original step budget,
and preservation of any prior readback. `driven` preserves the counter
invariant across queries. These guarantees do not require a typed frontier.

### Ordering open graphs

[`OpenOrder.lean`](Optimal/OpenOrder.lean) extends the projected-stack
interpretation to unresolved calls. At a free port the pointer machine
stops: it can neither return an answer nor conflict with a pending binder.
The interpretation records the lambdas preceding that stop, so shorter
queries remain covered. A port can be interpreted at each requested rank
without supplying a value. A separate scope condition proves that it really
is free, including beneath Scott field binders. The finite guard suffix
used in this proof is not allocated by the compiler.

For an admitted main, `OpenScott.preparedOrdered` gives `OrderedReturns`
on the prepared graph. `Stable` strengthens this to ordering after any
substitution that meets the ranked export interfaces. `Stable.expand`
preserves that property when a matching compiled member is expanded with
fresh fan labels. The proof interprets the member under the caller's
binders, using the same instance for recursive calls and the declared
instances for imports. Ordering depends only on erasure; fan separation
is proved independently.

`OpenScott.drivenOrdered` therefore gives ordering for the **whole final
graph** of any successful `drive` using the compiled source library,
not just the route taken by that query. It does not assert that a query
terminates or that one query reads an entire tree.

### Open beta-adequacy

[`OpenScott.prefixAdequate`](Optimal/OpenAdequacy.lean) starts with
an admitted program and a successful observation using an empty frontier
at depth `d`. At that **same depth** there is an open expansion with a
beta reduction to the encoded value. `Layers` starts with free ports and
adds independently compiled bodies by capture-avoiding placement. No
rank-compatible default is required. The reduction exists for every
labeling with the expansion's erasure.

The proof compares this expansion with an auxiliary closed compilation.
Only there, each unresolved port is replaced by the untyped term
`(λx. x x) (λx. x x)`. Its only beta step reproduces itself. The source
observation is unchanged by this completion (`completePrefix`), so the
existing closed evaluator simulation gives an erased reduction.
[`reflectValue`](Optimal/OpenBeta.lean) lifts that reduction back
to the open graph: marker steps can be skipped, substitution respects
free ports under binders, and a Scott constructor tree cannot contain
the marker. Neither the marker nor the auxiliary library is part of the
open graph.

`OpenScott.adequate` uses `finiteObservation` to obtain such an expansion
for every successful evaluation of an admitted recursive program.
`OpenScott.correct` combines this with projected-stack ordering to give
full tree readback after sharing the expansion, preserved by every
subsequent `Blocked.Extension`. This includes the obstruction illustrated
by [`readbackWithoutFrontier`](Optimal/Frontier.lean).

## Demand-driven completeness

For the syntax and admission rules, see the [erased Core specification](../lib/erased/spec.md).
For every admitted program with a finite source observation,
[`OpenScott.complete`](Optimal/Completeness.lean) gives a prepared main,
a finite library containing exactly the successfully compilable entries,
and a finite `Session` of actual `drive` calls. Each call starts at the root
of the preceding call's returned graph. The final graph is `Fresh.Safe` and
reads back the Scott encoding of the observation. `completeLibrary` works
with **any successful output** of `OpenScott.library`. The distinction matters:
admission does not require unused groups to compile.

* [Demand](Optimal/Demand.lean) counts missing insertions relative to a
   finite guide. A pointer step either agrees or demands a key that strictly
   decreases this count, even for aliases that spend no token steps. Histories
   identify binders, so fan labels need not coincide between the two graphs.
* [DemandTree](Optimal/DemandTree.lean) proves minimality of the lambda
   probes and processes children in order. Later links preserve earlier answers
   and inherited stacks. Only `drive` inserts code; the guide is proof evidence.

The session and its budgets are existential. This is not an executable strategy
for choosing probes or fuel, nor a proof that one cyclic graph may be shared
across recursive activations.

## Modal polarized nets

`Pine` is an independent Lean library. From `formalization`, run
`lake build Pine`. It does not import the ranked lambda calculus above.

- `Pine.Net` defines finite open nets. Wires are a partial matching of
   opposite polarities. An unwired port is a boundary only if it exists in
   the agent signature. `REF` is opaque. Integer operations use 60-bit words.
- `Pine.Stability` defines `Offers` by finite derivations from numbers,
   tagged pairs and labelled fan outputs. `Receives` follows one wire to an
   offer. A stable negative port records evidence about its current input,
   not a proof that an arbitrary consumer is read-only. `Net.typeOf` is a
   noncomputable specification, not an inference algorithm.
- `Pine.Interaction` specifies beta and matching-fan annihilation, unequal
   fan commutation, fan interactions with functions, pairs and numbers,
   arithmetic evaluation, operand flipping, operator commutation with SUP,
   binary constructor dispatch, product selection, polarized erasure,
   and REF expansion from closed, single-root bodies with fresh fan labels.
   A label denotes an identity, not a template site.
- `Pine.Copy` and `Pine.Preservation` prove transport of exact values, not
   just existence of a certificate. In the DUP/PAIR case the two fresh fans
   receive the original fields and each column of the commutation square
   offers the same tagged pair.
- `Pine.Refinement` proves preservation for a step and for a finite sequence.
- `Pine.Examples` contrasts a numeric producer with a pending reference,
   then constructs a complete DUP/NUM step on the numeric graph. The pair
   observing the fan still offers the pair of sevens after the step.

`Step defs before after` is a witness relating two well-formed nets, not
an evaluator. It specifies the replacement, an injective renaming of the
untouched nodes, a disjoint list of fresh nodes and the resulting wiring.
`Route` follows old wires through zero or more annihilated auxiliary pairs.
`Step.image` maps an old context port or a replaced socket to its residual
when one exists. Consumed principal ports and sockets spliced away by
annihilation have no residual. No stability premise is imposed on a step.

For any such residual, the polarity is unchanged and stable cannot become
ordinary. The converse is intentionally absent: evaluation can make a
previously ordinary port stable. `Reduces` follows a chosen port across
steps even as the number of nodes changes.

```lean
import Pine

#check Pine.Net.wire_dual
#check Pine.dup_outputs
#check Pine.Examples.shared_number
#check Pine.Examples.pending_reference
#check Pine.Examples.copyStep
#check Pine.Examples.copied_number
#check Pine.Step.offers
#check Pine.Step.receives
#check Pine.Step.preservation
#check Pine.Reduces.preservation
```

### Modal interfaces and observations

`import Pine.Observation` suffices for the abstract results below. This
dependency chain has no heap addresses, snapshot implementation or handle
agents. The two orders answer different questions:

- `PortType.Refines` tracks **evidence** through reduction. On either end
   of a wire, evidence of stability may be acquired but not lost.
- `PortType.Subtype` tracks **substitutability**. A stable producer may
   replace an ordinary producer. A consumer accepting ordinary inputs may
   replace one requiring stable inputs, not conversely. Duality reverses
   this order. A requirement is supplied separately, not deduced from the
   evidence at a negative port.

`Net.Supplies` connects the orders. Supplying stable input is equivalent
to offering a finite value; `Reduces.supplies` preserves any satisfied
requirement at a tracked output.

`Query.run` reads numbers, projects fields, branches on tags and combines
results with 60-bit arithmetic. `Represents.agree` proves that two ways of
exposing the same data agree on every query. `Net.expose` reads the actual
net one layer at a time, following fan inputs without reducing a redex.
Fuel bounds a path, not total work. Insufficient fuel can return `none`;
the stability proof gives a sufficient bound independent of the query.
The bound need not be the same after a rewrite.

```lean
import Pine.Observation

#check Pine.PortType.dual_subtype
#check Pine.Net.stable_supply
#check Pine.Reduces.supplies
#check Pine.Represents.agree
#check Pine.Net.stable_observation
#check Pine.Net.modal_contraction
```

`Net.modal_contraction` compares queries at a certified fan input with
queries at either output, including any tracked reduct of that output.
It does not require storing or even naming an immutable handle.

### Demand before observation

`Pine.Demand` asks when a pure query may probe a field path before running.
`Query.before_iff` gives the exact criterion for a fixed partial reader:
whenever the original query succeeds, the probe must succeed too. A probe
exposes the layer at the path, not the entire subtree. Here `none` denotes
an unavailable layer or failed observation, not a timeout in a running VM.

`Query.requiresPath` gives a sufficient test independent of the reader.
Take the union of requirements at arithmetic and the intersection across
tag alternatives. Descending through a field requires that particular
side. `Query.advance` proves equality with ordinary `Query.run` when this
test succeeds. The examples show why the converse fails for a known tag
and why probing an unused sibling can lose an otherwise successful read.

`Pine.Prefix` distinguishes visiting a site from returning an equal value.
`Query.visits` records sites in the left-to-right order of `Query.run`.
`Query.visits_required` proves that on success the endpoint of every
required path occurs in this trace. `Prefix.no_unconditional_advancement`
refutes the same statement without success: if the left operand is
unavailable, a defined right operand need not be visited. Even on success
the right probe is not an ordered prefix (`Prefix.not_prefix`), although
the partial results agree (`Prefix.same_result`). These are finite query
results, not a simulation theorem for the native scheduler.

The query must itself be demanded. A blocked certificate does not provide
such a query. These results do not cover effects, reordering failures,
mapping a graph residual to a path, or termination of the C demand stack.

### Termination under reordering

`Pine.Schedule` makes the work behind a layer explicit. A producer can
finish or request another site and branch on the returned layer. The
program can contain cycles. `Built` records finite successful publications
starting from an empty cache; it does not require every producer to finish.
`Request` uses the current cache, required paths, known constructors and
either strict arithmetic operand. It cannot pick an unknown alternative.

`Schedule.from_empty` proves that every maximal publication schedule
returns the ordinary word. Each publication removes a missing entry from
the ordinary witness. `Schedule.Refines.termination` lifts this to machines
whose intervening steps preserve the logical cache and decrease a local
measure. The measure may reset after a publication.

`Pine.Chase` instantiates this result. Starting a request, chasing one
dependency and publishing a layer are distinct moves. `earlier` proves
that every missing dependency occurs strictly earlier in the ordinary
construction. Only the proof measure uses that order, never `Move`.
`Schedule.chase_terminates` needs no fuel, fairness or termination premise
for the reordered run. This is a pure logical-site evaluator, not a proof
that C rewiring, compiled demand projections and fused calls implement it.

### Physical refinement

`Pine.Physical` relates a labelled graph path to an input site. `Aligned`
checks the constructor tags in a logical cache and follows the corresponding
fields. A DUP/PAIR `Crossing` with retained surroundings swaps a fan with
one field. `Crossing.residual`, `Swap.decreases` and `Shift.preserves`
transport the path and both operands of a ready arithmetic redex. They
preserve the field sequence and full label/side sequence separately and
remove one fan-before-field inversion. `publish` derives a scheduler store
from the physical result, a required aligned path and matching numeric code.

`Pine.Hybrid` proves `Schedule.Refines` for ordinary cursor moves interleaved
with these physical intervals. A handoff resumes the requested site.
`Pine.Retry` also permits a return to the saved fan with no new layer and
another admission. `admit_route` bounds inversions by hop count times field
count (at most 65536 times 512 for the checked route). `gated_numeric` uses
65536 admission credits. These are proof measures, not runtime counters
for every interaction. The cap alone does not control a single request.

`Pine.Closure` proves the argument and result walks of a copied lambda
whose binder feeds a binary CASE and whose result is that CASE's output.
The result pushes the chosen side; the test consumes it and restores the
caller context. With a matching logical `ask` and missing input, `case_chase`
proves strict dependency descent without a publication. The native fixture
`check_copied_case` checks both sides of the physical square and beta splice.

These are fragment results. The mixed machine admits a ready numeric focus,
not an arbitrary native APP or OPR. Its ordinary cursor is logical, and its
cache survives a handoff by construction. The closure lemmas do not make
arbitrary packed calls into numeric intervals. Neither the existence of
aligned site names across native rewrites nor the correctness of all compiler
projections follows from a successful route scan.

### Backward demand through sharing

`Pine.Backward` describes uses of one site in a pure partial reader.
`Use.accepts` states what successful consumption entails. `Use.needs`
tests one candidate path. Two independently required uses (`both`) must
both succeed, so either use can justify a probe. An unresolved alternative
can succeed through either branch, so both must require the probe. An
unused output provides no evidence, even for the root.

`field` consumes a matching path component. `enclosed` adds one when the
site is a child of a known parent. `selectedPair_accepts` connects field
uses to the two children of an exposed pair. `Use.sound` and
`Use.sharedPath_sound` prove availability of the required path conditional
on successful uses. Merely finding a wire to a second consumer does not
establish this premise. In particular, the graph-to-use extraction and
the C scheduler's implementation of a probe are not verified here.

### Recursive observations

`Pine.Recursive` represents demand by a state and a transition for each
constructor tag and side. `none` means no observation; a present state
requires a layer. `needs` follows a finite route, even for a cyclic machine.
`Known` checks the ancestors, not the target. `sound` proves availability
of the target from those tags and a finite `Accepts` derivation. A cycle
alone supplies no such derivation.

`compile` and `infer` transform an output machine into input requirements
for a small language of constructor clauses. Fields can be ignored,
inspected, forwarded, mapped lazily or passed to a strict recursive call.
`inferred` derives input acceptance from `Evaluates` and output acceptance.
Forcing a call to return a layer is distinct from demanding its payload.
`RecursiveExamples` checks branching recursion, a missing payload and two
different consumers of the same lazy transformation.

The OCaml query `Path_demand.infer` uses parameters starting at 1 after
the erased binder. Paths list tag and side pairs; `[]` requests the root. A true
answer is conditional on the given result observation and known input
ancestors. False includes unsupported graphs and exhausted fuel. This
query on compiler templates is not a verified translation to the clause
language and does not change scheduling.

### Downstream observations

`Pine.Paired.required` treats a strict accumulator fold over two inputs.
`Aligned depth` requires a nonempty constructor on both sides through the
requested position. When the result exists, both payloads there must be
numbers. `strict` proves that the fold cannot discard a missing accumulator.
Either side can end the traversal; the first can even stop it before the
second is inspected. The theorem does not assume equal lengths.

`Path_demand.Trace.run` follows the pure template
fragment with lazy arguments, including applications of captured functions.
The observer records inspected paths. Discard partial traces on failure.
This is input-dependent diagnostic evaluation, not a static summary or an
oracle for a live fan. Call numbers do not identify runtime residuals.

### Conditional products

`Pine.Distribution` models a finite outer spine of partial rows. `peel`
transports a common prefix through a successful split. Under `Uses`, a
consumer that inspects the next row and strictly folds each returned
column against a fixed operand, `shape` needs only the preceding columns.
`payload` also requires the current column and a nonempty opposite operand,
then applies `Paired.required`. The stopping examples permit a missing head.
The model assumes the consumer relation; it does not verify extraction or
the live fan routing used to recognize it.

### Residual identity

`Pine.Advance` follows tagged fields and labelled fan sides to a unique
physical port. `Path.transport` moves this path through a rewrite when
its intermediate nodes survive and both endpoints have images.
`Path.numeric` derives survival for a ready arithmetic redex and locates
the resulting word. `cross` identifies the selected fan side behind a
field after an open pair commutes. These are local facts, not termination
or a bound on an arbitrary sequence of scheduled interactions.

`Pine.Labels` interprets a finite fan walk with a stack of sides per
label. `cancel_walk` replaces equal DUP/SUP hops by a splice.
`commute_walk` exchanges unequal hops across a physical square. Both
preserve the mapped endpoint and remaining stacks for the selected route.
`unresolved` shows that an unrelated DUP cannot supply a missing SUP
choice, even without assumptions on the two exits. This interpretation
is a local routing invariant, not a rule for admitting suspended work.

`Pine.Operator` extends this interpretation to OPR/SUP distribution.
`Labels.operator_routes` follows the new result SUP to an operator with
the original opcode and orientation. Its principal input sees the remaining
choices, while the operand DUP restores the entire incoming context.
`Labels.operator_observation` preserves partial numeric observations for
addition, subtraction, multiplication, equality and signed less-than when
the selected input and other operand have mapped peers with agreeing reads.
It needs no information about the unselected branch. Without a choice both
observations are unresolved. Native SWI selects an arm rather than reading
two numbers and is outside this theorem.

`Pine.Switch` represents SWI as a separate agent sharing the OPR/SUP
square geometry. `Labels.switch_observation` follows the label to a test
with the remaining choices, then uses zero/nonzero to select a field of
the branch pair with the original choices restored. Only the selected
test and, if it returns a word, the selected arm need agreeing reads at
mapped peers. `unused_arm` allows the other arm to be unavailable.
`direct_delayed` compares an immediate untagged PAIR read with delivery
by a SELECT/PAIR splice, assuming the selector is already wired to the
chosen output. It does not prove that suspended work reaches that splice.

`Pine.Select` composes the two steps observed after delayed selector
creation. Given the initial SELECT wiring and its retention as the next
splice's negative agent, `Labels.select_delivery` derives which untagged
PAIR the DUP/PAIR square supplies. The same CASE consumer reaches a DUP
for the test-selected field, with the original label and side. Given
images of that field's peer across both steps, `Labels.select_walk`
reaches its residual and pushes the fan side, not the test arm. Neither
field needs to be a completed value. This describes a particular sequence,
not a guarantee that demand schedules it.

`Labels.case_after_fan` follows a retained binary CASE through the next
tagged DUP/PAIR crossing and dispatch. It derives the selected constructor,
handler result socket and both payload fan routes without `Offers` for
the fields. Native fused handler application, unary case and immutable
handle opening are separate implementation steps, not part of this proof.

`Pine.Residual` separates keeping a node from routing a use to a new
node. `Step.no_reuse` excludes the consumed principals and fresh targets
from the keep relation. `Retained.agent` preserves the agent along a
sequence of keep witnesses. `Step.pair_routes` recovers the two distinct
copies and two distinct field fans from the commutation square, including
the crossing wire for each (side, field). It needs neither stable fields
nor a complete value. This proves a local routing fact, not a correspondence
between C allocation serials and Lean nodes.

The diagnostic row `["arguments", root, slot, fuel, bindings, queries]`
observes formal arguments. Each query is `[chain, parameter, depth]`;
the chain lists callees from the caller just inside the root through the
target, and the parameter is one-based. `modal-unique` checks for a single
syntactic reference at each step. `modal-enter` numbers actual activations
per query, including calls that ignore the argument. `modal-argument` gives
the query, activation and observed route. Never union different activations
to justify a use. The experiment requires a completed walk, a unique chain,
exactly one activation and a matching tagged path. These conditions alone
do not establish that a particular live edge is that formal.

### Compact conditional observations

`Pine.Runs` indexes bounds by a tagged initial edge, optional repeated
edge and optional final field. `extend` proves that accepting just the
next observed length preserves support at every smaller positive length.
`probe` connects this invariant to `Recursive.sound` given a successful
observation and known ancestor tags. A repeated edge and a final payload
have independent bounds. This does not justify extrapolation.

The compiler diagnostic accepts `"runs"` in place of `"arguments"`.
It cuts recognized strict recursive accumulator calls, observing the
actual accumulator but leaving the returned number opaque. An unknown
switch test aborts the diagnostic. Only completed walks with a unique
syntactic chain and one seen activation emit rules. This is an
input-dependent experiment: skipped activations, translation from
templates and the physical work of a fan are not covered by the proof.

### Operational admissibility

`import Pine.Operational` adds direct consumers without importing the heap
or changing `Agent` or `Step`. The reference execution is an ordinary graph
rewrite. The direct execution takes sites in any faithful representation
of its inputs. Neither execution is defined in terms of `Query.run`.

- `Direct.dup` returns the same site on each side without inspecting it.
   `Step.direct_dup` identifies the physical result on each side of a
   number copy or pair commutation and relates it to that site, including
   observations after further tracked reductions.
- `Direct.eval` reads two numeric layers. `Step.direct_eval` identifies
   the actual result socket and literal produced by an ordinary ready `OPR`.
   Stability alone does not imply numeric shape: pairs are rejected.
- `Direct.start` retains the first word, operation and original order bit.
   The ordinary `flip` rule instead stores the word in a literal wired to
   an operator with the opposite order bit. `Reduces.pending` preserves this
   correspondence while the request principal survives. `Step.direct_delayed`
   combines the flip, any such finite delay, and the final numeric step.
   It proves equality at the final result socket even for subtraction.

```lean
import Pine.Operational

#check Pine.Step.direct_dup
#check Pine.Step.direct_eval
#check Pine.Step.direct_flip
#check Pine.Reduces.pending
#check Pine.Step.direct_resume
#check Pine.Step.direct_delayed
```

These are conditional simulations of specific ordinary interactions. They
do not show that a pending operand will arrive, that a request survives
every rewrite, or that replacing a whole scheduler preserves execution.

### Binary constructor elimination

`Pine.Case` compares direct reads with ordinary local graph steps. `case2`
accepts constructor tags 1 and 2. `select` splits an untagged product
(`pair 0`), both for the handler table and for destructuring the payload.
The ordinary dispatch allocates a selector, application, payload product
and eraser. `Direct.case2` instead reads one layer and returns the chosen
side and two existing sites, in field order. It rejects other shapes.

```lean
import Pine.Case

#check Pine.Step.direct_case
#check Pine.Step.select_handlers
#check Pine.Step.beta_delivery
#check Pine.Step.direct_fields
#check Pine.Local.erase_ref
#check Pine.Local.erase_lam
```

These results relate the dispatch layout, selected and discarded wires,
handler argument and return path, and delivered fields. The splice proofs
require the indicated external endpoints to have residuals. Erasing a
reference does not unfold it. Erasing a lambda leaves a positive `void`
at the binder and a negative `erase` at the body. Pair erasure propagates
two negative erasers. This is not a termination proof for garbage removal.

`Pine.Examples.Binary.dispatchStep` witnesses an ordinary tag-2 step on
open nets with distinct fields, a handler product and a connected result.
The proofs are per interaction, not a scheduler or arbitrary-arity `CASE`
simulation. The ordinary rules do not require stable inputs.

### Separation and certification

`Pine.Separation` models two private nets with injective physical slot maps
and a fixed read-only representation. The ownership map reserves slots for
each worker. `Action.rewrite` uses an ordinary `Step`: retained nodes keep
their slots and new nodes must use slots owned by that worker. `Action.read`
runs a query on the worker's shared input into a private result register.
Both workers may use the same root. `Separated.advance` proves preservation
using the rewrite partition. `diamond` proves either order executes with
the same final state, for the same private allocation choices.

Worker-private wires are local by construction. This does not verify the C
cut traversal, cross-thread publication, mutable buffer reference counts,
or reclamation. The examples compute a sum and product on one shared row,
commute a `DUP`/`NUM` step with a read, and reject a placement where only
the mutable fan overlaps.

`Net.certify` consumes one unit per visit, passing unused fuel from the
first field to the second. Unlike the per-path limit in `Net.expose`, this
bounds total visits even with repeated fan paths. It returns a value and
remaining fuel or `none` (including insufficient budget). Every successful
check supplies an `Offers` proof, and every finite offer has a sufficient
budget. The checker is a reference algorithm, not extracted runtime code.

```lean
import Pine.Separation
import Pine.Certification

#check Pine.Separation.Separated.disjoint
#check Pine.Separation.Separated.advance
#check Pine.Separation.diamond
#check Pine.Net.certify_sound
#check Pine.Offers.certify
```

### Static inference and open nets

`Pine.Inference` solves for **offers**. A number is true, a pair requires
both fields, and either fan output requires its principal input. Other
outputs start and stay false. A field reads its wired producer, or the
input assignment if unwired. A free positive output is not an assumption.
Starting at false, every nonstationary round gains at least one fact, so
the length of `ports size` (three slots per node) suffices for every input
assignment. `fixed` and `least` characterize the result. With no assumptions,
`stable_iff` recovers `Net.Stable` on **all** ports by including receipts.
This is a round bound, not a work bound for the recursive evaluator or a
fuel bound for constructing the potentially much larger value tree.

`Pine.Summary` runs the same rounds symbolically. For an output, `none`
means blocked, `some []` unconditional, and `some deps` requires every
listed input. Pair formation takes union, so two paths through a fan need
only one certificate. `exact_summary` holds for every Boolean assignment;
`principal` says that any sufficient set must contain all dependencies.
`dependency_input` restricts them to unwired negative ports.

`Pine.Connection` models an injective embedding preserving agents and
existing wires. In such a graph, an output with a dependency list offers
a value **iff** every listed socket receives one. `Connection.blocked`
rules out an offer by connection alone. A rewrite can change the template;
this analysis does not predict readiness after evaluation or ownership of
the storage holding a value.

```lean
#check Pine.Inference.fixed
#check Pine.Inference.least
#check Pine.Inference.stable_iff
#check Pine.Inference.exact_summary
#check Pine.Inference.principal
#check Pine.Inference.dependency_input
#check Pine.Inference.Connection.summary_iff
#check Pine.Inference.Connection.blocked
```

### Contraction of certified data

`Pine.Contraction` models an immutable heap as an array of numbers and
tagged pairs of addresses. `Heap.store` appends a finite value once;
`Heap.store_correct` proves exact readback and preservation of all previous
reads. The encoder stores a tree, without deduplicating equal subtrees.
`Net.snapshot_representation` chooses one snapshot and one root before
quantifying over future tracked reductions and queries. The array reader
and every such net reader agree given sufficient net fuel, including on
shape mismatches. The result covers the finite read-only query language,
not arbitrary computations or interactions that consume the tracked port.

`Pine.Sharing` defines `Shared`, an alternative observation judgment. On
the selected fan, ordinary forwarding is disabled. Both outputs read the
same address, with no access to the producer through those outputs.

- `Pine.contraction`: given a fan receiving a certified value and a heap
   address reading that value, `Shared` and `Offers` agree in both directions
   at **every** port of the original net. `snapshot_contraction` constructs
   the heap and address from the certificate and an arbitrary initial heap.
- `Step.contraction`: given an ordinary structural step at that fan, each
   output has a replacement principal port. Following it through any finite
   sequence of reductions with a residual, the resulting offers agree exactly
   with reads of the shared address. This covers DUP/NUM and DUP/PAIR.
- `Examples.one_cell_contraction` compares the enclosing pair after a
   concrete DUP/NUM rewrite with both branches reading the same heap cell.

```lean
import Pine

#check Pine.Heap.store_correct
#check Pine.Net.snapshot_representation
#check Pine.snapshot_contraction
#check Pine.Step.contraction
#check Pine.Examples.one_cell_contraction
```

The observations here are finite numeric and tagged-pair certificates.
The shared judgment changes how these are observed, not how arbitrary
consumer agents step. There is no bisimulation of two executing runtimes,
theorem about timing or termination, or proof of safe publication and
reclamation. The structural step relation itself does not guarantee
progress or confluence.

## Build and inspect

Run `lake build` from this directory with the toolchain pinned in
[lean-toolchain](lean-toolchain). The library has one entry point,
[Optimal.lean](Optimal.lean). To inspect the theorem and its
assumptions:

```sh
lake env lean --stdin <<'LEAN'
import Optimal
open Optimal.Source.Scott.StackRoute
#check admittedOrdered
#check correct
#print axioms correct
open Optimal.Source.Unfold
#print axioms finiteObservation
#print axioms prefixCorrect
#print axioms recursiveCorrect
#print axioms noUniversalFrontier
#print axioms Optimal.Blocked.correct
#print axioms Optimal.Blocked.driven
#print axioms Optimal.Blocked.Extension.preserves
#print axioms Optimal.Fresh.expandErase
#print axioms Optimal.Source.OpenScott.query
#print axioms Optimal.Source.OpenScott.preparedOrdered
#print axioms Optimal.Source.OpenScott.Stable.expand
#print axioms Optimal.Source.OpenScott.drivenOrdered
#print axioms Optimal.Source.OpenScott.reflectValue
#print axioms Optimal.Source.OpenScott.prefixAdequate
#print axioms Optimal.Source.OpenScott.adequate
#print axioms Optimal.Source.OpenScott.correct
#print axioms Optimal.Source.OpenScott.complete
#print axioms Optimal.Source.OpenScott.completeLibrary
#print axioms readbackWithoutFrontier
LEAN
```