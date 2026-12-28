# The compilation pipeline

Follow the `Math.twice` example from [Modules](modules.md).
When compiling `math.opt`, the compiler knows the body of `twice` but
not its callers. When compiling `client.opt`, it knows the argument `21`
but should have no need for the library's source. The representation at
that boundary determines which checks and optimizations remain possible.

```mermaid
flowchart TD
    Source[OptML source] --> Parse[Sedlex and Menhir]
    Parse --> Plan[Resolve names and elaborate modules]
    Plan --> Core[Dependent Core checking]
    Core --> Erase[Erase indices and resolve references]
    Erase --> Rank[Check erased types and ranks]
    Rank --> Lower[Lower to graph templates]
    Rank -->|Native build| Scalar[Select scalar groups]
    Scalar -->|Graph wrappers and remaining bodies| Lower
    Scalar --> C[Generated C functions]
    Lower -->|Library| Artifact[.olib]
    Lower -->|Client| Link[Link and specialize]
    Artifact -->|Templates| Link
    Link --> Fold[Emit and optimize image]
    Fold --> Image[.sine]
    Fold --> Host[Host C compiler]
    C --> Host
    Runtime[SINE runtime] --> Host
    Host --> Exe[Standalone executable]
```

## From text to definition groups

`lib/lang/lexer.ml` turns indentation into layout tokens. The Menhir grammar
has distinct entry points for a program, a library implementation and an
interface. That distinction matters before type checking: only an executable
has a `main` expression. The incremental parser retains positions for errors.

`Elaborate.run` resolves modules into a scope and a plan. `Package.build`
processes the plan in dependency order. A recursive group is the unit at
which members can refer to each other before any member is exported. A
functor application relocates symbols and type families and specializes the
corresponding groups. Sealing controls which names a client may see.

## Why check twice?

The dependent checker has information that the graph compiler will discard.
For example, matching a vector constructor refines the length used to check
the branch. `Checking.group` also validates annotated total definitions so
their equations can participate in conversion. Erasure removes the evidence
for impossible cases and the arguments used only as indices.

The next question concerns the executable term: can its bindings and data
layouts be assigned consistent ranks? `Desugar.resolve` produces erased
groups with references to binders and definitions. `Analyze.group` checks
these groups and produces a reusable constraint scheme. A successful Core
derivation alone does not establish that such a scheme exists.

## The entry point

`Compile.client` builds local definitions, combines them with imports and
checks `main` against that environment. For an `Io.t<unit>` entry point it
inserts `Io.finish` to obtain a world transition. An ordinary result uses
the pure entry path. Both become the root of the linked graph, including
in native builds. This is why `--report` can list several native functions
and still describe `main` as a graph entry point.