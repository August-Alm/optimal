# OptML

OptML (pronounced "optimal") is an experimental functional programming
language based on optimal reduction. The compiler command remains `optimal`.

[The OptML Book](docs/src/index.md) starts with sharing and length indices.
See [building and publishing the book](docs/README.md) for the searchable
site and automatically generated standard library reference.

Install the build dependencies with `opam install . --deps-only`.
The library codec uses `yojson` and `ppx_deriving_yojson`. The
frontend uses Menhir and Sedlex.

## VS Code

With Node.js 22 or later, npm, and the compiler dependencies installed, run
from the repository root:

```bash
npm --prefix editors/vscode ci
opam exec -- npm --prefix editors/vscode run package
code --install-extension editors/vscode/optml.vsix --force
```

Reload the VS Code window and open a `.opt` or `.opti` file in a trusted
workspace. The extension includes syntax highlighting, the native language
server and the standard library for the platform it was built on. Repackage
and reinstall after compiler changes, or set `optml.serverPath` to the
absolute path of `_build/default/bin/lsp.exe` for development.

The server checks unsaved changes and shows parser, type, signature and rank
errors in Problems. A `.opt` file with a matching `.opti` is a library;
otherwise it is a program requiring `main`. An unpaired `.opti` is parsed
only. Both buffers of a pair can be edited at once. Imports use compiled
`.olib` files, so rebuild dependencies before saving the importing file.
Search order is `optml.libraryPaths` (absolute or workspace-relative),
`_build/default/stdlib/compiled` in the workspace, the importing file's
directory, then the bundled standard library. Run **OptML: Restart Language
Server** after changing settings.

Other editors can launch `opam exec -- dune exec optml-lsp` over stdio
with full-document synchronization. Use `initializationOptions.libraryPaths`
for search directories or pass `-I DIR` to the server for fallback directories.
Run `opam exec -- dune build bin/lsp.exe @stdlib` and then
`npm --prefix editors/vscode test` to test the protocol.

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

Set `SINE_WORKERS=8` to try [parallel reduction](SINE/README.md#parallel-reduction)
without recompiling the image. The default is one worker.

The compiler emits direct sharing graphs. Set `SINE_PROFILE=1`
to see definition expansions and fan commutations grouped by compilation site.
Run `opam exec -- dune runtest` for the compiler and native readback tests.

## Compiler information

The CLI prints errors on stderr with a stable code, definition and source
excerpt when available. For example, `def main: int = 1 + true` produces:

```text
error[E0301]: expected `int`, found `bool`
 --> example.opt:1:21, in main
	|
1 | def main: int = 1 + true
	|                     ^^^^
```

`E01xx` covers input and syntax, `E02xx` name resolution, `E03xx` type and
signature checking, and `E04xx` rank and layout constraints. A rank cycle
is reported at the definition or recursive group whose constraints failed.
Signature mismatches can show both the `.opti` and `.opt` declarations.

Library clients can opt into the same information by putting parsing and
compilation in a single `Source.check` scope:

```ocaml
open Optimal

let compile file text imports =
	Source.check file (fun () -> Compile.client imports (Lang.parse text))
```

The result is `Ok image` or `Error reports`. Each `Information.t` includes
the code, message, blame, optional span and definition, secondary labels,
notes and optional help. Positions count characters from one; the end is
exclusive. Use `Information.render_all ~source reports` for text or
`List.map (Information.to_json ~source) reports` for Yojson values, where
`source` maps a filename to its optional contents. Use `Source.in_file`
within the scope to parse a second file such as a library signature.

## Standalone executables

```sh
opam exec -- dune exec optimal -- --native --report examples/map_parallel.opt /tmp/map
/tmp/map -s
```

The optional `--report` lists native signatures and explains which definitions
stay in the graph. It describes the selection before graph folding, not a
runtime profile. For example, `iterate` and `transform` compile to native
functions, while `map` stays in the graph because it is polymorphic. `main`
always enters through SINE. Imported library bodies are not recompiled.

`--native` uses the host `cc` (GNU C11 and pthreads) to link the SINE runtime,
graph image and generated scalar functions into one executable. Without an output
argument it writes `SOURCE.exe` in place of `SOURCE.opt`. No separate runtime,
image or library files are needed to run it. `-l`, `--fold`, `SINE_WORKERS`
and `SINE_PROFILE` work as for graph execution. `-s` counts graph interactions,
not calls or iterations inside generated C functions.

After checking types and ranks, the compiler looks for monomorphic functions
with one or more scalar arguments and a scalar result. Scalars can be any
mix of `int`, `float` and `bool`. Native extraction
supports arithmetic, comparisons, conditionals, scalar `let` bindings and
fully applied calls to eligible earlier functions or members of the same
recursive group. For example, both functions here can run in C:

```ocaml
def square (value: int): int = value * value
def sum_squares (count: int): int =
	if count <= 0 then 0 else square count + sum_squares (count - 1)
```

Every member of a recursive group must pass the demand check. Each path must
need every argument, possibly through another strict scalar call. A local
binding that might be skipped must have a provably terminating initializer
(currently, a call-free expression). Otherwise the group stays in the graph,
so a discarded expression cannot introduce divergence.

Tail calls within a group jump directly to the next body with simultaneous
argument updates. Non-tail recursion saves return frames on a growable heap
stack. Integers wrap at 60 bits. Every float operation discards the low four
bits of its double result, just as in SINE. Graph calls with more than two
arguments pack the leading scalars into a temporary buffer; calls between
native functions do not need this packing. Partial application remains in
the graph.

Fully applied calls to the standard `Float` operators can run directly in
extracted functions. The compiler recognizes their compiled operator wrappers,
not their names. Other imported functions stay in the graph.
Omit `--native` to produce a portable SINE image. Run
`opam exec -- perl examples/bench_iterate.pl` to compare the original graph,
handwritten C operator, automatic native build and OCaml on the same map.
`opam exec -- perl examples/bench_percent.pl` compares graph, native and OCaml
execution on binary input. String operations still use SINE operators, but
scalar helpers such as the byte classification predicate can run in C.

## Separate compilation

Every library needs an implementation and a sibling signature with the same
base name. Executable programs with `main` do not need a signature. For
example, `math.opt`:

```ocaml
def add (x: int) (y: int): int = x + y
def twice (x: int): int = add x x
```

Its required `math.opti` lists the public interface:

```ocaml
val twice: int -> int
```

Only `twice` is visible to clients. `add` remains available to the compiled
implementation. A missing file or a declaration that the implementation
does not satisfy fails the build. An empty signature exports nothing.
Use the same declarations as in `sig ... end`, with the wrapper optional.
For example, `type t` hides the representation, while a full type declaration
exposes its constructors or record fields. See [stdlib/string.opti](stdlib/string.opti)
and [examples/vectors.opti](examples/vectors.opti).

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
`Boxes.box<int>`, `Boxes.Box<int> 21` or `Boxes.box.Box<int> 21`.
The client needs only the compiled artifacts, not the `.opt` or `.opti` files.
Changing the output path or using `--library NAME` does not change where
the compiler looks for the signature: it always uses the source path.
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

Use `type list<'a> = List.t<'a>` or `type t = int` to give an existing type
another name. Aliases forward all parameters and indices in order and preserve the
original type, constructors and visibility. A library can repeat the alias
in its signature, and use `module Alias = Math` there to re-export a module.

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

`functor (M: S) (N: T) => body` abbreviates `functor (M: S) => functor (N: T) => body`.
Apply it as `F(A)(B)`. Signatures also accept `functor (M: S) (N: T) -> U`.

`Inc.one` is private. Signatures can specify abstract families (`type t`),
constructor declarations, polymorphic values and nested modules. Abstract
families hide constructors. Functors take structures and can return another
functor. To export the signature and functor above, omit `main` from
`ops.opt` and provide `ops.opti`:

```ocaml
signature Op
module Inc : Op
module Twice : functor (X : Op) -> sig
	val run: int -> int
end
```

`signature Op` re-exports the named signature defined in the implementation.
Compile as `ops.olib`, then use `import Ops` and
`module AddTwo = Ops.Twice(Ops.Inc)` in another file. Application relocates
compiled references and checks the argument's rank constraints. Same-group
recursion remains monomorphic in type parameters. Rebuild older artifacts for
format v9, which stores record field labels as part of each type declaration.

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
and can include erased binders. Function types use `->`; lambdas and match arms use `=>`.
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
surrounding type or infers a result from the first reachable arm. Definition
parameters and results remain annotated, but lambdas can use `fun x => x + 1`.
`fun x y => t` means `fun x => fun y => t`. Each parameter can have its own
annotation, as in `fun (x: int) y => x + y` or `fun (x: int) (y: int) => x + y`.
Calls to polymorphic definitions can omit the entire type argument list:
`map increase ds` and `map (fun x => x + 1) xs` infer their instantiations
from the arguments and expected result. Explicit applications such as
`map<int, int>` remain available. Local bindings are monomorphic; unresolved
types need an annotation or explicit instantiation.

## Comments

`//` starts a comment that runs to the end of the line. Blank and comment-only
lines do not affect indentation. Inside a string, `//` is ordinary text.

```text
// A single slash still means division.
def main: int = 84 / 2 // 42
```

In an `.opti` file, place a documentation comment immediately above a
declaration. Hovers show the signature followed by the rendered Markdown.
Completion items use the same documentation.

```optml
(** Opens a file handle at the supplied path using the given `mode`.

	Use `with_file` to close the handle automatically. *)
val open_file: string -> mode -> t<handle>
```

A blank line *inside* the block separates paragraphs. A blank line between
the block and declaration detaches it. Contiguous `//` lines above a
declaration and trailing `//` comments also work.

The v11 `.olib` format embeds the entire public `.opti` text, including
comments. Rebuild older libraries and their dependents. Consumers need only
the compiled libraries. Local signatures, including unsaved edits, take
precedence over embedded text.

## Computation blocks

```text
module Id = struct
	def bind<'a, 'b> (value: 'a) (next: 'a -> 'b): 'b = next value
	def return<'a> (value: 'a): 'a = value
end

def main: int =
	do Id
		let! x = Id.return 20
		let! y: int = Id.return (x + 1)
		match! Id.return (y, 21) with
		| (left, right) => return left + right
```

`do M` requires an in-scope module path with `bind` and `return`. End the
header with a newline and indent the first step further than the `do` keyword.
Align subsequent steps with the first one. A dedent ends the block; there are
no braces.
`let! x = e` passes `e` and `fun x => rest` to `M.bind`. An annotation on
`x` applies to the continuation parameter, not to `e`. `match! e with`
binds the result to a fresh name and matches it. Ordinary `let` and `match`
inside the block do not call `bind`.

End each path with `return v` to call `M.return v`, or `return! t` to use
an existing computation `t` unchanged. For example, the arm above could
end with `return! Id.return (left + right)`. Blocks use ordinary calls and
lambdas, so the same rank and capture restrictions apply.

## Standard IO

An `Io.t<'a>` describes an action returning an `'a`. Only `main: Io.t<unit>`
receives SINE's world token. The [public signature](stdlib/io.opti) hides
the token, the action constructor and the native transitions. Binding an
action twice performs it twice; merely constructing it does nothing.

```text
import Io

def main: Io.t<unit> =
	do Io
		let! bytes = Io.read
		let! _ = Io.write bytes
		return ()
```

Build [Result](stdlib/result.opti) before Io. The compiler finds transitive
dependencies beside the importing library. Rebuild old IO images and the
runtime together: the native calling convention has changed.

```sh
make -C SINE sine
opam exec -- dune exec optimal -- stdlib/result.opt stdlib/result.olib
opam exec -- dune exec optimal -- stdlib/io.opt stdlib/io.olib
opam exec -- dune exec optimal -- -l stdlib/io.olib examples/hello.opt examples/hello.sine
printf hello | ./SINE/sine examples/hello.sine
```

`Io.read` reads up to 4096 bytes from stdin. `Io.write` and `Io.write_error`
return byte counts. `Io.put_str` and `Io.put_line` return `unit`; only the
latter adds a newline. `Io.get_line` removes the terminating LF and raises
`Io.EndOfFile` if there are no more bytes.

### Files and errors

`Io.with_file` opens once, runs the callback and closes the handle on both
success and IO failure. `Io.open_file` and `Io.close_handle` give manual
control over the lifetime. A closed handle stays invalid even if another
file reuses its slot. The standard streams cannot be closed.

```text
import Io

def write_lines (file: Io.handle): Io.t<unit> =
	do Io
		let! _ = Io.write_handle file "First\n"
		return! Io.write_handle file "Second\n"

def main: Io.t<unit> = Io.with_file "output.txt" Io.Write write_lines
```

`Io.Read` requires an existing file. `Io.Write` creates or truncates,
`Io.Append` creates or appends, and `Io.ReadWrite` creates or opens without
truncating. `Io.read_file`, `Io.write_file`, and `Io.append_file` manage
the handle for you. Both file writers now return `Io.t<unit>`, not a count.
Writes are not atomic: failure may leave a partial file.

`Io.read_handle file limit` accepts 0 through 1048576 bytes and returns an
empty string at EOF. `Io.get_line_handle` follows `Io.get_line` semantics.
The prototype supports 253 simultaneous file handles and uses unbuffered
descriptors, so `Io.flush_handle` validates the handle but does not sync to disk.

`Result.t<'a, 'e>` has `Ok` and `Err` constructors and supports `do Result`.
Io uses it internally. A failed action skips subsequent binds. `Io.catch`
receives an `Io.error` with `kind`, `operation`, `message` and `code` (OS
error number, or -1 for EOF). `Io.fail` raises or propagates an IO error.

```text
import Io

def recover (err: Io.error): Io.t<string> =
	match err.kind with
	| Io.NotFound => Io.return "missing"
	| _ => Io.fail err

def main: Io.t<unit> =
	do Io
		let! bytes = Io.catch (Io.read_file "input.txt") recover
		return! Io.put_line bytes
```

`Io.finally action cleanup` always runs cleanup after the action returns a
result. `Io.bracket acquire release body` does so only after acquisition
succeeds. If both body and cleanup fail, the body's error wins. These
guarantees cover synchronous IO errors, not process termination. Uncaught
errors go to stderr and exit with status 1.

## Constructors and tuples

```text
type list<'a> =
	| Nil : list<'a>
	| Cons : 'a -> list<'a> -> list<'a>

def first_or_zero (xs: list<int>): int =
	match xs with
	| Nil => 0
	| Cons x rest => x

def main: int =
	let prepend = Cons 42
	first_or_zero (prepend Nil)
```

Every tag has a signature, including nullary tags. `A : int -> bool -> example`
takes two fields (`A 1 true`), while `B : int * bool -> example` takes one
tuple (`B (1, true)`). Match them as `| A n flag => ...` and
`| B (n, flag) => ...`. Constructors can be passed as functions or partially
applied. The checker infers constructor type arguments from the expected type
and supplied fields. Here `42` determines the element type of `Cons`, and
`prepend` expects a `list<int>`, so `Nil` needs no annotation. When neither
source determines the type, use an explicit argument such as `Nil<int>`.

`int * bool * string` is a flat triple, distinct from `int * (bool * string)`.
Tuple patterns can nest in constructor fields, `let`, a single tuple match arm,
and typed parameters such as `def fst<'a,'b> ((x,_): 'a * 'b): 'a = x`.
Each `_` ignores one field without forcing it. Nested constructor patterns
are not supported.

## Records

```text
type person = { name: string; age: int }

def birthday (p: person): person =
	{ name = p.name; age = p.age + 1 }

def main: int =
	let ada = { age = 41; name = "Ada" }
	(birthday ada).age
```

Records are nominal: two declarations with the same fields define distinct
types. Give each field exactly once, in any order. A literal uses its expected
type or, without one, the unique visible non-generic record with those labels.
For example, given `type box<'a> = { value: 'a }`, write
`let b: box<person> = { value = ada }`. Projections chain (`b.value.age`)
and bind more tightly than function application. Reading one field does not
force the others.

## Primitive values

The primitive types are `int`, `float`, `bool`, `string`, and `unit`. The only value of `unit`
is `()`. An empty parameter list binds one anonymous runtime argument of
type `unit`, so `answer` below has type `unit -> int` and `answer ()` has
type `int`.

```text
def answer (): int = 42
def main: int =
	let get () = answer ()
	get ()
```

## Standard library

Build all standard modules together, then pass just the umbrella artifact:

```sh
opam exec -- dune build @stdlib
opam exec -- dune exec optimal -- -l _build/default/stdlib/compiled/stdlib.olib client.opt client.sine
```

`import Stdlib` makes `Stdlib.List`, `Stdlib.Vector`, `Stdlib.Option` and all
other standard modules available. Add `open Stdlib` to use their short names
and the [public aliases](stdlib/stdlib.opti), including `option`, `result`,
`nat`, `list`, `vector` and `io`. Individual imports still work.

```text
import Stdlib
open Stdlib

def xs: list<int> = List.initialize 3 (fun i => i + 1)
def ys: vector<int>(Succ (Succ Zero)) = VCons 15 (VCons 21 VNil)

def main: int =
	let add = fun x y => x + y
	List.foldl add 0 xs + Vector.foldr add 0 ys
```

### Lists and vectors

[List](stdlib/list.opti) uses `Nil` and `Cons`. `List.initialize count f`
uses indices 0 through `count - 1`, returning `Nil` for nonpositive counts.
`List.unfold seed step` repeatedly calls `step` on the current state.
`Some (item, next)` emits an item and advances the state; `None` ends the list.
For example, `List.unfold 3 (fun n => if n = 0 then None else Some (n, n - 1))`
produces 3, 2, 1. `List.head`, `List.last`, `List.get` and `List.find` return
options. `List.tail Nil` is empty. `List.map2` and `List.zip` stop at the
shorter input.

[Vector](stdlib/vector.opti) uses `VNil` and `VCons`. Its length index has
type [Nat.t](stdlib/nat.opti), with constructors `Zero` and `Succ`.
`Nat.add` adds two naturals; `Nat.of_int` maps nonpositive integers to `Zero`.
Bind a computed length with `let n = Nat.of_int count` before using it as a
dependent argument. `Vector.initialize n f` uses zero-based integer indices.
`Vector.unfold n seed step` takes exactly `n` steps, so each step returns a
pair directly. `Vector.head` and `Vector.tail` require a nonempty vector;
`Vector.map2` and `Vector.zip` require equal lengths. `Vector.to_list` drops
the length index without changing element order.

Both modules use `foldl f seed xs` for `f (f seed x) y` and `foldr f seed xs`
for `f x (f y seed)` on two elements `x`, `y`. `map`, `mapi`, `get`, `find`,
`exists`, `for_all`, `length`, `is_empty` and `replicate` are available on both.

### Sets and dictionaries

[Set](stdlib/set.opti) and [Dict](stdlib/dictionary.opti) are functors
parameterized by [Comparable.COMPARABLE](stdlib/comparable.opt).
The comparison must define a consistent total order: negative means less than,
zero means equal, and positive means greater than. For example:

```text
import Stdlib
open Stdlib

module Numbers = Set(Float)
module Scores = Dict(Int)

def main: int =
	let scores = Scores.insert 1 42 Scores.empty
	Option.get_or 0 (Scores.find 1 scores)
```

`Int.t` and `Float.t` are aliases for `int` and `float`. Both modules provide
`compare` returning `-1`, `0` or `1`. `Float.compare` treats signed zeros as
equal and orders all NaNs together before every non-NaN value.

Updates return new collections without changing their inputs. `insert` replaces
an equal key (and its value for dictionaries); in `from_list` the last equal
key wins. `find` returns an option. `to_list` and `foldr` follow comparison
order; sets also provide `union`, `intersection`, and `difference`.

Both collections use persistent weight-balanced trees. Nodes cache subtree
sizes, so `size` reads the root count. Lookup, insertion and removal follow
a logarithmic path. Updates rotate a node when one subtree exceeds three
times the size of the other, except when the node has at most one descendant.

`from_list` sorts and deduplicates entries in O(n log n) time, then builds a
balanced tree in one in-order pass over the sorted entries. Set operations
merge ordered traversals in linear time and build a balanced result. `union`
and `intersection` retain the left representative when keys compare equal.
These costs count tree and list operations, not SINE interactions or the cost
of forcing deferred work.

`fold_map mapper combine identity collection` maps each set element or
dictionary key/value pair, then combines the results in comparison order.
`combine` must be associative and `identity` a two-sided identity, since
each empty subtree contributes it. Commutativity is not required.

```text
import Stdlib
open Stdlib
module Scores = Dict(Int)

def main: int =
	let scores = Scores.insert 2 10 (Scores.singleton 1 22)
	Scores.fold_map (fun key value => key * value) (fun x y => x + y) 0 scores
```

Unlike `foldr`, `fold_map` reduces each subtree without passing an accumulator
from the other subtree. This does not guarantee a parallel handoff in SINE.
Run `opam exec -- perl examples/bench_fold_map.pl` to compare the two folds
with one and eight workers. Timings include collection construction. The
benchmark checks the results and profiles worker tasks in separate runs.

## Options and conversions

[Option](stdlib/option.opti) defines `Option.t<'a>` with `Option.None` and
`Option.Some value`. Like [Result](stdlib/result.opti), it supports `bind`,
`return` and computation blocks. `Option.map f value` transforms a `Some`;
`Result.map f value` transforms an `Ok`, and `Result.map_error f value`
transforms an `Err`. Both modules provide `get_or fallback value`.

```text
import Option
import Int

def add (left: string) (right: string): Option.t<int> =
	do Option
		let! x = Int.parse left
		let! y = Int.parse right
		return x + y

def main: int = Option.get_or 0 (add "20" "22")
```

[Int](stdlib/int.opti), [Float](stdlib/float.opti) and [Bool](stdlib/bool.opti)
each provide `parse` and `to_string` for UTF-8 text. Parsing consumes the whole
string and returns `Option.None` on failure. Whitespace is not stripped.

- `Int.parse` accepts signed decimal digits in the signed 60-bit range.
- `Float.parse` accepts an optional sign, at least one digit and at most one
	`.` or `,` separator. Exponents are not accepted. `Float.to_string` uses a
	dot and no exponent for finite values, preserving signed zero. Nonfinite
	values print as `nan`, `inf` or `-inf` and are not accepted by `parse`.
- `Bool.parse` accepts only `true` and `false`, exactly as `Bool.to_string` emits them.

Build `Option` first and keep the compiled libraries together:

```sh
opam exec -- dune exec optimal -- stdlib/option.opt stdlib/option.olib
for name in int float bool; do
	opam exec -- dune exec optimal -- -l stdlib/option.olib stdlib/$name.opt stdlib/$name.olib
done
```

## Floats

Write `2.0`, `-0.125`, or `6.02e23` for a `float`. SINE stores the upper 60 bits
of an IEEE 754 double: one sign bit, 11 exponent bits and 48 fraction bits.
Literals and the result of each operation discard the four lowest bits.

`+`, `-`, `*`, `/`, `%`, `=`, `!=`, `<`, `<=`, `>` and `>=` work on two floats
without an import. Integers are not implicitly converted. `%` uses `fmod`, so
`-5.5 % 2.0` is `-1.5`. Floating division by zero gives infinity or NaN.
Signed zeros compare equal; NaN compares unequal to every value, including itself.

```text
import Float

def hypotenuse (x: float) (y: float): float =
	Float.pown (Float.pow x 2 + Float.pow y 2) 0.5

def main: float = hypotenuse 3.0 4.0
```

Build `Float` with `Option` as above and pass `-l stdlib/float.olib`.
The [Float signature](stdlib/float.opti) also exposes these pure C operations:

| Function | Type | Meaning |
| --- | --- | --- |
| `Float.pow` | `float -> int -> float` | Integer exponent, including negative powers |
| `Float.pown` | `float -> float -> float` | Floating exponent |
| `Float.exp`, `Float.log` | `float -> float` | Natural exponential and logarithm |
| `Float.floor`, `Float.ceiling` | `float -> float` | Round down or up |
| `Float.round` | `float -> float` | Nearest integer, ties away from zero |
| `Float.of_int` | `int -> float` | Convert to 60-bit float |
| `Float.to_int` | `float -> int` | Truncate toward zero; return 0 for nonfinite or out-of-range values |

Rebuild the portable runner with `make -C SINE`. Both portable and `--native`
executables print a `float` main in decimal. With `--native`, `hypotenuse`
above runs in C, including both power operations.

## Strings

Strings are immutable byte sequences. Literal text is UTF-8; escapes include
`\n`, `\r`, `\t`, `\0`, `\"`, `\\`, `\xFF` (one byte) and `\u{03BB}`
(one Unicode scalar). `++` concatenates strings, associates to the left and
has the precedence of `+`. It needs no import. All other string operations
are functions in [stdlib/string.opt](stdlib/string.opt).

```text
import String
def main: string =
	let greet (name: string) = "Hello, " ++ name ++ "!"
	greet (String.slice 2 3 "λabc")
```

Build the library and run the example as `client.opt`:

```sh
make -C SINE sine
opam exec -- dune exec optimal -- stdlib/string.opt stdlib/string.olib
opam exec -- dune exec optimal -- -l stdlib/string.olib client.opt client.sine
./SINE/sine client.sine
```

`String.length` counts bytes. `String.get s i` returns a byte (0 to 255),
or **0** for a negative or out-of-range index. Check bounds separately to
distinguish a missing byte from NUL. `String.byte` uses the low eight bits.
`String.index_of_byte b s` and `String.index_of_slice sub s` return the first
zero-based byte offset or `-1` if absent. An empty slice starts at 0. A byte
outside 0 to 255 never matches. For example, `String.index_of_slice "a" "λa"`
returns 2 because the first character occupies two UTF-8 bytes.
`String.take s n` and `String.drop s n` clamp the split to the string bounds.
`String.slice s start count` drops `start` bytes then takes `count` bytes.
These operations can split a UTF-8 character. `String.compare` returns -1,
0 or 1 in unsigned byte order. Use `String.equal` for content equality.

`external get : string -> int -> int = "GET"` binds a registered pure
operator, not a C symbol or an IO call. The compiler checks the signature
and builds an ordinary curried function. See [SINE](SINE/README.md#custom-operators)
for the registration protocol.

## Dependent Core

[The vector library](examples/vectors.opt) defines length-indexed vectors,
`head`, `tail`, `map` and `replicate`. Compile it with
`opam exec -- dune exec optimal -- examples/vectors.opt examples/vectors.olib`.
A client beside that library can write:

```text
import Vectors
open Vectors
def main : int = head<int>{Zero} (replicate<int> (Succ Zero) 42)
```

`head` takes an erased predecessor `{n:nat}` and a `vec<'a>(Succ n)`.
The empty case is impossible. `replicate` takes a runtime `(n:nat)` because
it matches on the length. The vector itself stores only the element and tail
in each `Cons`, just like a list.

### Total functions in indices

Put `@total` on its own line before `def` to make a checked function available
in indices. The annotation covers the entire group, including every `and`
member. The name `total` remains an ordinary identifier.

```text
import Stdlib
open Stdlib

@total
def add (m: nat) (n: nat): nat =
	match m with
	| Zero => n
	| Succ k => Succ (add k n)

def pair: vector<int>(add (Succ Zero) (Succ Zero)) =
	Vector.append (VCons 40 VNil) (VCons 2 VNil)

def main: int = Vector.head pair + Vector.head (Vector.tail pair)
```

The standard library already provides `Nat.add` with this annotation.
`Vector.append` returns `vector<'a>(Nat.add m n)`. Matching the first vector
reveals whether `m` is `Zero` or `Succ k`, so the checker can reduce the sum
to `n` or `Succ (Nat.add k n)` respectively. No length addition runs at runtime
for this type. Ordinary value calls to `Nat.add` still work.

All calls within a recursive group must pass a strict subterm in a common
argument position. See the [Core specification](lib/core/spec.md) for the
supported fragment. Rebuild older compiled libraries with `dune build @stdlib`
for the standard library and recompile any other `.olib` files.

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
