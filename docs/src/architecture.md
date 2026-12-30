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
    Lower -->|Library| Artifact[.olib]
    Lower -->|Client| Link[Link and specialize]
    Artifact -->|Templates| Link
    Link --> Emit[Emit polarized PINE image]
    Emit --> Scalar[Extract scalar functions · native only]
    Scalar --> Fold[Optimize residual graph]
    Fold --> Fused[Extract fused scalar functions · native only]
    Fused --> Regions[Fuse arithmetic kernels · native only]
    Regions --> Demand[Infer scalar demand]
    Demand --> Image[Final PINE image]
    Image -->|Graph build| File[.pine file]
    Image -->|Native build| Host[Host C compiler]
    Scalar -.-> C[Generated C functions and kernels]
    Fused -.-> C
    Regions -.-> C
    C --> Host
    Runtime[PINE runtime] --> Host
    Host --> Exe[Standalone executable]
```

Both builds follow the same image through the compiler. **Emit** means
assembling an in-memory graph, not writing a file. `Emit.image` replaces
template-local references with definition numbers and relocates fan labels.
An ordinary build skips the native-only steps and writes the optimized
image to a `.pine` file.

With `--native`, the dashed arrows show what the compiler also translates
to C. **Before folding**, `Scalar.extract` can still recognize whole
functions from their binders and calls. It replaces eligible definitions
with graph wrappers. **After fusion**, `Scalar.fused` checks newly formed
functions whose intermediate data structures have disappeared. Finally,
`Scalar.regions` finds arithmetic
chains left in the graph, so constant folding gets the first opportunity
to simplify them. The host compiler combines the final image, generated C
and PINE into one executable. See [Native scalar compilation](native.md).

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

## Finding a pass in the source

The directories under `lib/` hold the representations. Follow a definition
through these OCaml modules to see where each representation changes:

| Module | Responsibility |
| --- | --- |
| `Elaborate` | Resolve scoped declarations into interfaces and a compilation plan. |
| `Checking` | Check dependent types, refine indices and establish branch coverage. |
| `Desugar` | Erase static arguments and resolve relative references. |
| `Analyze` | Check erased terms, eliminate local lets and infer rank schemes. |
| `Lower` | Turn erased expressions into [polarized graph templates](polarity.md) with local fan labels. |
| `Package` | Assemble checked groups and templates into a library artifact. |
| `Compile` | Check the client entry point in the environment of the imports. |
| `Link` | Select reachable instances, specialize callbacks and plan relocations. |
| `Emit` | Relocate references and fan labels to build the PINE image. |
| `Scalar.extract` | In native builds, replace eligible function groups with graph wrappers. |
| `Fold` | Reduce and compact the residual graph. |
| `Scalar.fused` | In native builds, check the surviving producer-consumer loops. |
| `Scalar.regions` | In native builds, fuse remaining linear integer operations into kernels. |
| `Pine.demands` | Infer per-argument demand when writing the final image. |