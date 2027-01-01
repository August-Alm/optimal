# Performance

Two questions matter when estimating the cost of an OptML program. Which
computations does the result actually require? Of those, which can run as
fast native loops instead of individual graph interactions?

## From source to a sharing graph

Consider `examples/sharing.opt`. How many times will `triangular 100` run?

```optml
{{#include ../../examples/sharing.opt}}
```

Start at `main` and follow the demand for its result. To choose a branch,
`again` needs `k`. While `k` is positive, it passes a new `sweep` expression
as `last` and discards the old one. Passing that expression does **not**
require computing its sum. Only at `k = 0` does `again` return `last`,
so only the final sweep is demanded. The countdown still takes 10,000
recursive steps.

Now look inside that sweep. It applies the same function to `100`, `99`,
and so on down to `1`. Each application needs a different `x`, but
`triangular 100` does not depend on `x`. The graph lets all 100 applications
share that computation. This is a different saving: the earlier sweeps
were **unused**, whereas this sum is **used many times but computed once**.

The shared value is `5050`, and the arguments themselves sum to `5050`:

\\[
\\sum_{x=1}^{100} (5050 + x) = 100 \\cdot 5050 + 5050 = 510050.
\\]

## Observe the work

First disable static folding so that work done by the compiler does not
obscure what happens at runtime:

```sh
opam exec -- dune exec optimal -- --fold off examples/sharing.opt _build/unfolded.pine
PINE_PROFILE=1 ./PINE/pine _build/unfolded.pine -s
```

The answer is `510050`. `-s` reports interactions, elapsed time and
throughput. Interactions include graph bookkeeping, so they are not a
count of source-level calls. `PINE_PROFILE=1` also reports how often PINE
expands each numbered definition. In this build the counts are:

| Definition | Expansions | Why |
| --- | ---: | --- |
| `main` | 1 | Enter the program. |
| `again` | 10,001 | Count down from 10,000 through zero. |
| `sweep` | 101 | Traverse 100 arguments and reach the base case once. |
| `triangular` | 101 | Compute one triangular number, including its base case. |

Try changing `again 10000 0` to `again 1 0` and recompiling. The countdown
shrinks, but the final sweep and its shared sum require the same work.
Then restore the original program and compare with default folding:

```sh
opam exec -- dune exec optimal -- examples/sharing.opt _build/sharing.pine
PINE_PROFILE=1 ./PINE/pine _build/sharing.pine -s
```

Folding can move work to compile time or change the graph that gets copied.
Keep the folding mode fixed when comparing execution strategies.

## Native integer loops

By default the compiler emits a graph image. With `--native` it compiles
eligible scalar functions to C and links them with the graph and PINE into
a standalone executable. Ask the compiler which functions it selected:

```sh
opam exec -- dune exec optimal -- --native --report examples/sharing.opt _build/sharing-native
_build/sharing-native -s
```

Here only `triangular` becomes native. `sweep` takes a function argument,
and `again` builds a call to `sweep` that may never be needed. PINE still
decides when the shared sum is demanded. Once demanded, the native code
computes it without returning to the graph for each addition. Since the
addition follows the recursive call, `triangular` uses an explicit stack
for the pending additions.

For a direct loop, look at `examples/map_parallel.opt`. It maps an integer
function over a list and consumes the result with a strict right fold:

```optml
def iterate (count: int) (value: int): int =
  if count <= 0 then value
  else iterate (count - 1) ((value * 3 + 1) % 100003)

def transform (value: int): int = iterate 500 value
```

```sh
opam exec -- dune exec optimal -- examples/map_parallel.opt _build/map.pine
opam exec -- dune exec optimal -- --native --report examples/map_parallel.opt _build/map-native
./PINE/pine _build/map.pine -s
_build/map-native -s
```

`iterate` and `transform` run as native code while polymorphic `map`
stays in the graph. When a mapped value is demanded, PINE enters `transform`,
which calls `iterate` directly. Each tail call updates `count` and `value`
and jumps back to the loop test. All 500 iterations run before the result
returns to the graph. `--report` explains
whole-function choices before folding. The build summary counts distinct
[region kernels](native.md#extracting-a-region-without-losing-sharing) extracted
after folding. Neither count measures runtime calls.
Compare the answer and elapsed time, not just interaction counts: an entire
native loop can run without incrementing PINE's counter for its iterations.

## Make the hot path visible

Use a named, monomorphic helper with fully applied `int`, `float` or `bool`
arguments and a scalar result. Keep list traversal and IO outside the loop.
Prefer tail calls when possible. A parameter needed only in one branch can
prevent extraction: eager evaluation might force a diverging argument.
The compiler examines reachable linked graphs, including functions from
separately compiled libraries. Use `--native --report` on the client to see
which imported functions and specialized instances were selected.

## Measure the graph separately

```sh
PINE_PROFILE=1 ./PINE/pine _build/map.pine -s
PINE_WORKERS=8 PINE_PROFILE=1 ./PINE/pine _build/map.pine -s
```

Look for actual handoffs. Two expensive operands may still share a producer
that prevents separation. Conversely, a list fold can expose independent
work even without a balanced tree. Faster native kernels may leave too little
work per task to justify parallelism. Time repeated runs without profiling
on the same machine and keep the input and folding mode fixed.

For a graph-heavy program, compare default folding with `--fold off`.
Passing a named callback unchanged through recursion can enable linker
specialization even with folding disabled.

## Reproducing the benchmarks

The default is four workers. Set `PINE_WORKERS` at execution time without
recompiling. `PINE_PROFILE=1` includes fan commutations by compilation site.
Run the comparisons from the repository root:

- `opam exec -- perl examples/bench_engines.pl` compares PINE with SINE at
  commit `ac525ba` (which must be available locally). Pass a previous PINE
  executable as an optional argument to include it in the same run.
- `opam exec -- perl examples/bench_iterate.pl` compares the graph, a
  handwritten C operator, automatic native extraction and OCaml.
- `opam exec -- perl examples/bench_percent.pl` compares graph, native and
  OCaml execution on binary input. Byte classification can run in native
  code even though string operations still use PINE operators.
- `opam exec -- perl examples/bench_fold_map.pl` compares `foldr` with
  `fold_map` using one, four and eight workers. Timings include construction;
  the script checks answers and profiles worker tasks separately. `tasks`
  counts handoffs; `peak_helpers` counts overlapping private worker jobs,
  excluding the caller. `subtrees` counts jobs that entered a transferred
  traversal and `subtree_calls` counts further expansions of that same
  definition across helpers, including empty children. `subtree_splits`
  counts child jobs that entered the traversal after a helper divided its
  branch. These are included in `tasks`. For speedup, compare
  medians against the same fold with one worker.

The comparison needs the Scott compiler at `80da213` as well as SINE.
It builds each workload twice. `SINE1`, `SINE4`, `Scott1` and optional
previous runtimes use the Scott image, with polarity tags and hints removed
only for SINE. The other PINE columns use the current compiler's tagged
data. SINE cannot interpret `CASE`. The script checks every answer and
requires equal sequential interaction counts only for matched Scott images.
Times are medians
of five runs in rotating order, excluding compilation, graph loading and
printing. The two sharing examples use `--fold off`.

Compare `auto4` (four workers with automatic scheduling) against `SINE4` across
all seven rows. `private4` and `shared4` force the two policies separately
to reveal where automatic selection helps or hurts. With `PINE_PROFILE=1`,
`scheduler=0` means no pool started, `1` means private and `2` means shared.
Four workers do not guarantee four dedicated cores. Repeat close results
under comparable load before treating a small difference as a win.