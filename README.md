# Optimal

This is an experimental compiler for a functional programming language,
based on optimal reduction.

Install the build dependencies with `opam install . --deps-only`.
The library codec uses `yojson` and `ppx_deriving_yojson`. The
frontend uses Menhir and Sedlex.

## Usage

Build the runtime with
```bash
make -C SINE sine
```

Compile and run an executable (a source file with a 'main' function) with
```bash
opam exec -- dune exec optimal -- examples/sharing.opt examples/sharing.sine
./SINE/sine examples/sharing.sine -s
```

The compiler emits direct sharing graphs. Set `SINE_PROFILE=1`
to see definition expansions and fan commutations grouped by compilation site.
Run `opam exec -- dune runtest` for the compiler and native readback tests.

## Separate compilation

A library contains ordinary type declarations and definition groups, without `main`. For example, `math.opt`:

```ocaml
def twice (x: int): int = x + x
```

A client `client.opt` imports the compiled module by name:

```ocaml
import Math
def main : int = Math.twice 21
```

```sh
opam exec -- dune exec optimal -- math.opt math.olib
opam exec -- dune exec optimal -- client.opt
./SINE/sine client.sine -s
```

An `.olib` output selects a library build and derives `Math` from `math.opt`.
`import Math` looks for `math.olib` beside the source. Add `open Math` after
the import to write `twice 21`. Qualified types and constructors work too:
`Boxes.box<int>`, `Boxes.Box<int>(21)` or `Boxes.box.Box<int>(21)`.
The client needs no library source and produces a standalone SINE image.
Use `--library NAME` to set the module name and `-l FILE` to supply artifacts
in other locations. These flags do not put names into scope:

```sh
opam exec -- dune exec optimal -- --library stats -l math.olib stats.opt
opam exec -- dune exec optimal -- -l stats.olib -l math.olib report.opt
```

Dependencies are resolved beside the importing artifact or from `-l` files in
any order. Only imported libraries and their dependencies are recorded.
Rebuild dependents when a required artifact changes. Imports and opens are
lexical, not re-exported. `module Alias = Math` explicitly exports an alias.

## Signatures and functors

```ocaml
signature Op = sig
	val step : int -> int
end

module Inc : Op = struct
	def one : int = 1
	def step : int -> int = fun (x:int) => x + one
end

module Twice = functor (X : Op) => struct
	def run : int -> int = fun (x:int) => X.step (X.step x)
end

module AddTwo = Twice(Inc)
def main : int = AddTwo.run 40
```

`Inc.one` is private. Signatures can specify abstract families (`type t`),
constructor declarations, polymorphic values and nested modules. Abstract
families hide constructors. Functors take structures and can return another
functor. A library can export signatures and functors: omit `main` above,
compile as `ops.olib` from `ops.opt`, then use `import Ops` and
`module AddTwo = Ops.Twice(Ops.Inc)` in another file. Application relocates
compiled references and checks the argument's rank constraints. Same-group
recursion remains monomorphic in type parameters. Rebuild older artifacts for
format v6, which records primitive types explicitly in dependent signatures.

The versioned JSON artifact contains named data declarations, dependency
fingerprints, signatures, one symbolic rank scheme per group, and graph
templates with leading parameter kinds, Scott handler field counts, local
fan labels and symbolic reference tables. It contains
no expression bodies. Fan paths are represented by the graph wiring itself.
The checksum detects accidental changes; it does not authenticate code. Use
only trusted artifacts and images.

## Functions and inference

`def twice (x: int): int = x + x` expands to
`def twice: int -> int = fun (x: int) => x + x`. Parameters can be repeated
and can include erased binders. Function types and match arms still use `->`.
Local functions use the same shorthand: `let increment (x: int) = x + 1`
expands to `let increment = fun (x: int) => x + 1`.

```text
def apply (f: int -> int) (x: int): int = f x
def main: int =
	let increment (x: int) = x + 1
	apply increment 41
```

`let` bindings and `match` results accept optional type annotations. The
checker infers a binding from its value. It checks match arms against the
surrounding type or infers a result from the first reachable arm. Parameter
types and definition results remain explicit.

The primitive types are `int`, `bool`, and `unit`. The only value of `unit`
is `()`. An empty parameter list binds one anonymous runtime argument of
type `unit`, so `answer` below has type `unit -> int` and `answer ()` has
type `int`.

```text
def answer (): int = 42
def main: int =
	let get () = answer ()
	get ()
```

## Dependent Core

[The vector library](examples/vectors.opt) defines length-indexed vectors,
`head`, `tail`, `map` and `replicate`. Compile it with
`opam exec -- dune exec optimal -- examples/vectors.opt examples/vectors.olib`.
A client beside that library can write:

```text
import Vectors
open Vectors
def main : int = head<int>{Zero} (replicate<int> (Succ(Zero)) 42)
```

`head` takes an erased predecessor `{n:nat}` and a `vec<'a>(Succ(n))`.
The empty case is impossible. `replicate` takes a runtime `(n:nat)` because
it matches on the length. The vector itself stores only the element and tail
in each `Cons`, just like a list. Index conversion is limited to variables
and constructors. See the [Core specification](lib/core/spec.md) for rules
and limits.

## Compiler stages

```mermaid
flowchart TD
	Source[Optimal source] --> Parse[Parse and elaborate modules]
	Parse --> Core[Dependent Core: check indices and coverage]
	Core --> Erased[Erase indices and resolve runtime references]
	Erased --> Check[Erased type checking, let elimination and rank analysis]
	Check --> Lower[Lower to SINE graph templates]
	Lower --> Package[Package library]
	Package --> Library[(.olib: interface, schemes and templates)]
	Library -->|Imported interfaces| Parse
	Library -->|Rank constraints| Check
	Library -->|Compiled templates| Link
	Lower -->|Executable entry point| Link[Link and specialize static arguments]
	Link --> Emit[Relocate references and fan labels]
	Emit --> Local[Reduce local interactions]
	Local --> Inline[Expand small acyclic definitions]
	Inline --> Fans[Commute fans within budget]
	Fans --> Unfold[Unfold recursion with known inputs]
	Unfold --> Fuse[Fuse recurring producer-consumer pairs]
	Fuse --> Compact[Prune and renumber the residual graph]
	Compact --> Image[(.sine image)]
	Image --> Runtime[Demand-driven SINE runtime]
```

The directories under `lib` own the representations. The top-level modules
transform between them:

| Module | Transformation |
| --- | --- |
| `Elaborate` | Scoped module syntax to `modules` interfaces and compilation plans |
| `Checking` | Dependent Core typing and branch refinement |
| `Desugar` | Checked Core to erased terms and relative references |
| `Analyze` | Local let elimination and checking to `analysis` rank schemes |
| `Lower` | Erased expressions to `templates` with local references and fans |
| `Package` | Checked groups and templates to a `library` artifact |
| `Compile` | Client source and `linker` imports to an admitted graph entry point |
| `Link` | Reachable templates to `instances` with reference and fan relocations |
| `Emit` | Relocated instances to a `sine` image |
| `Fold` | Linked image to a reduced, compacted `sine` image |

Each imported use gets fresh rank variables and layout rows. The client solves
the combined constraints, but never rechecks or lowers imported bodies.
SINE still assigns fresh fan identities at expansion.

## Static arguments

After rank checking, the linker specializes direct recursive calls such as
`map<day, day> increase ds`. It checks the compiled wiring: a function
parameter must be forwarded unchanged at the same position on every self-call
and otherwise used only as a function. Its actual argument must be a direct
reference to a definition with a leading lambda. Captured closures, shared
arguments reached through a fan, and changing parameters stay dynamic.

The linker removes the static binder, its fan tree and the corresponding
applications, and wires the callback's named reference into each use. This
shares code, not a single runtime evaluation of the callback. Calls with the
same callee, positions and callback targets reuse one graph instance across
erased types. Distinct callbacks can produce distinct instances, including
when the callee and callback come from separate libraries. The linker creates
at most 64 specialized variants per image and retries without specialization
if the image runs out of static fan labels.

## Static folding

Executable builds reduce the linked graph after rank checking, specialization
and relocation. Library builds retain the original templates, so the linker
can still recognize callbacks. `--fold` selects a cumulative stage:

| Mode | Additional work |
| --- | --- |
| `off` | No folding; static argument specialization still runs |
| `local` | Contract constructor pairs, propagate erasure and literals, evaluate known switches and primitive operations, and prune unreachable definitions |
| `inline` | Expand small definitions with acyclic dependency closures and reduce again |
| `fans` | Commute fans through constructors, operators and distinct fans, and annihilate matching descendants |
| `unfold` | Unfold recursive calls when a literal argument lets reduction select a branch |
| `full` (default) | Fuse directly connected recursive producers and consumers into residual loops |

```sh
opam exec -- dune exec optimal -- --fold local examples/map.opt
```

Reduction includes active pairs under binders, without running the program.
Inlining accepts bodies of at most 16 nodes and spends at most 48 copied
nodes per caller. Fan commutation is limited to 32 steps per definition or
less for small graphs. A result growing by more than eight nodes in that
stage is discarded. If copying exceeds the image's fan-label budget, the
compiler falls back to an earlier stage.

Unfolding tries one recursive call at a time. It can reduce `repeat f 3`
under a lambda even when `f` is unknown. Each caller has a budget of 32
steps and 512 copied nodes, with at most 64 additional residual nodes.
Unknown branches and unproductive calls stay in the image.

Fusion recognizes a producer that matches its last argument or returns
an `if` result, feeding the last argument of a Scott consumer. It moves the
consumer into each producer branch, keeping the other arguments dynamic.
When the same producer-consumer pair recurs, the linker redirects it to a
new loop shared by all matching call sites. It can repeat this process for
a chain such as `last_or z (map f (map g xs))` after callback specialization.
A fan between the traversals prevents fusion. The pass considers at most
64 distinct pairs, requires direct self-recursion, and rejects a fused body
larger than the two input bodies together. This is a bounded graph rewrite,
not general evaluation of arbitrary recursion.

Rebuild the runtime with `make -C SINE sine` before running full-fold images.
Descendants of a fan can now share a label within a definition. Older runners
assign them unrelated identities and can give incorrect results.