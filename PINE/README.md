# PINE: Polarized Interaction Net Engine

The [polarity rules](../docs/src/polarity.md) specify the executable agents.
OptML emits polarized agents during lowering. Linking and reduction preserve
their orientations, and the writer packs their tags directly into `.pine`
images. Rebuild older `.olib` libraries to use polarized templates.
Section 1 uses sign-erased notation only to illustrate the common wiring.

PINE is a small C runtime with optional parallel reduction for an experimental functional language and for exploring optimal reduction. It reduces nets of symmetric interaction combinators, extended with references, numbers, operators, byte buffers and IO. The design is inspired by HVM2 and keeps its node set, but it uses a different memory layout, has native buffers, and performs IO inside the reduction instead of in an outer loop.

## 1. Symmetric interaction combinators (2-SIC)

### 1.1 Agents and ports

Every cell has **1 principal port** (`p`) and `n` **auxiliary ports** (`a1`, `a2`, ...):

| Agent | Symbol | Arity | Ports |
| :--- | :---: | :---: | :--- |
| **Constructor** | ζ  | 2 | `p` (principal), `a1`, `a2` |
| **Duplicator** | δ | 2 | `p` (principal), `a1`, `a2` |
| **Eraser** | ε | 0 | `p` (principal only) |

An **active pair** occurs whenever two cells are connected via their principal ports (`p <-> p`).

### 1.2 Interaction rules (6 total)

Let $\alpha, \beta \in \{\zeta, \delta\}$ represent the two binary agent types.

#### A. Annihilation rules (same agent type)

When two cells of the **same kind** meet at their principal ports, both cells are deleted and matching auxiliary ports are wired directly together.

1. **Constructor–Constructor ($\zeta \bowtie \zeta$):**
   $$\zeta(p;\, a_1, a_2) \bowtie \zeta(p;\, b_1, b_2) \implies (a_1 \leftrightarrow b_1),\; (a_2 \leftrightarrow b_2)$$

2. **Duplicator–Duplicator ($\delta \bowtie \delta$):**
   $$\delta(p;\, a_1, a_2) \bowtie \delta(p;\, b_1, b_2) \implies (a_1 \leftrightarrow b_1),\; (a_2 \leftrightarrow b_2)$$

3. **Eraser–Eraser ($\varepsilon \bowtie \varepsilon$):**
   $$\varepsilon(p) \bowtie \varepsilon(p) \implies \emptyset \quad \text{(both cells vanish)}$$

> **Note on "Symmetric":** Unlike Lafont's original interaction combinators (where one annihilation rule crosses auxiliary wires `a1 <-> b2, a2 <-> b1`), in **2-SIC** both ζ and δ annihilate identically without crossing wires.

#### B. Commutation rules (different agent types)

When two cells of **different kinds** meet at their principal ports, they pass through and duplicate each other.

4. **Constructor–Duplicator ($\zeta \bowtie \delta$):**
   $$\zeta(p;\, a_1, a_2) \bowtie \delta(p;\, b_1, b_2) \implies \begin{cases} \delta(a_1;\, x_1, x_2), \quad \delta(a_2;\, y_1, y_2) \\ \zeta(b_1;\, x_1, y_1), \quad \zeta(b_2;\, x_2, y_2) \end{cases}$$

   ```text
      a1       a2              a1         a2
       \       /                |         |
       [   ζ   ]               [δ]       [δ]
           |                   / \       / \
           p        ===>     x1   x2   y1   y2
           |                  \    \   /    /
       [   δ   ]               \    \ /    /
       /       \                \    X    /
      b1       b2               [ζ]     [ζ]

                                 |       |
                                 b1      b2
   ```

5. **Constructor–Eraser ($\zeta \bowtie \varepsilon$):**
   $$\zeta(p;\, a_1, a_2) \bowtie \varepsilon(p) \implies \varepsilon(a_1),\; \varepsilon(a_2)$$

6. **Duplicator–Eraser ($\delta \bowtie \varepsilon$):**
   $$\delta(p;\, a_1, a_2) \bowtie \varepsilon(p) \implies \varepsilon(a_1),\; \varepsilon(a_2)$$

   ```text
      a1       a2              a1       a2
       \       /                |        |
       [ α ∈ {ζ,δ} ]   ===>    [ε]      [ε]
           |
           p
           |
          [ε]
   ```

### 1.3 Compact algebraic summary

For $\alpha, \beta \in \{\zeta, \delta\}$ with $\alpha \neq \beta$:

* **Binary Annihilation:** $\alpha(p;\, a_1, a_2) \bowtie \alpha(p;\, b_1, b_2) \implies a_1 \leftrightarrow b_1,\; a_2 \leftrightarrow b_2$
* **Nullary Annihilation:** $\varepsilon(p) \bowtie \varepsilon(p) \implies \emptyset$
* **Binary Commutation:** $\alpha(p;\, a_1, a_2) \bowtie \beta(p;\, b_1, b_2) \implies \beta(a_1;\, x_1, x_2),\; \beta(a_2;\, y_1, y_2),\; \alpha(b_1;\, x_1, y_1),\; \alpha(b_2;\, x_2, y_2)$
* **Erasure Commutation:** $\alpha(p;\, a_1, a_2) \bowtie \varepsilon(p) \implies \varepsilon(a_1),\; \varepsilon(a_2)$

## 2. Extensions to 2-SIC

The runtime distinguishes the two orientations of each structural family.

| Agent | Arity | Meaning |
| :--- | :---: | :--- |
| `LAM`, `APP` | 2 | binder and application |
| `PAIR`, `SELECT` | 2 | products, tagged constructors, branch trees and field decomposition |
| `CASE` | 2 | strict outer match, with a handler tree and a result wire |
| `DUP` *l*, `SUP` *l* | 2 | negative and positive fans with a 12-bit site *l* and fresh dynamic identity |
| `ERA` | 0 | ε |
| `REF` *d* | 0 | a reference to definition *d*, a closed net with one free port |
| `NUM` | 0 | a number: a 60-bit integer, or a double with its low 4 bits cut |
| `FLOAT_RESULT` | 0 | a terminal float for `pine_show`; arithmetic still uses `NUM` |
| `OPR` *op* | 2 | an operator: `x` at the principal port, `y` at the first auxiliary port, result at the second |
| `BUF` | 0 | an immutable byte buffer |
| `TOK` | 0 | the world token, which orders IO; the runtime creates exactly one |

### 2.1 Rules

| Pair | Action |
| :--- | :--- |
| `LAM`–`APP`, `PAIR`–`SELECT`, `DUP`–`SUP` with equal identity | annihilate, as in 1.2 |
| binary – binary, otherwise | commute, as in 1.2 |
| demanded `REF` | replace the reference by a fresh copy of its definition |
| `NUM`, `BUF` or `TOK` – `OPR` | operate (2.2) |
| any other nullary – binary | copy the nullary agent to both auxiliary ports |
| nullary – nullary | both vanish |

The copying rule covers erasure and the duplication of numbers and buffers by a `DUP`.

### 2.2 Operators

An operator fires when both `x` and `y` are values (`NUM`, `BUF` or `TOK`), in whichever order they arrive. Unary operators ignore `y` but still wait for it, so give them a literal 0. Numbers are untyped: the operator decides whether it reads an integer or a float.

| Operator | `x`, `y` | Result |
| :--- | :--- | :--- |
| `ADD` `SUB` `MUL` `DIV` `REM` `AND` `OR` `XOR` `SHL` `SHR` | integers | integer; division by zero gives 0 |
| `EQ` `LT` | integers | 0 or 1 |
| `FADD` `FSUB` `FMUL` `FDIV` | floats | float |
| `FLT` | floats | 0 or 1 |
| `ITOF` `FTOI` | number, ignored | converted number; `FTOI` truncates toward zero, returning 0 outside the signed 60-bit range or for NaN |
| `FRESULT` | float, ignored | mark the final result for decimal display |
| `LEN` | buffer, ignored | length |
| `GET` | buffer, index | byte, or 0 if out of range |
| `CAT` | buffer, buffer | concatenation |
| `BYTE` | integer, ignored | one-byte buffer |
| `PUSH` | token, value | token; the value becomes an argument of the next `CALL` |
| `CALL` | token, function number | a pair (token, result of the foreign function) consumed by `SELECT` |

`SWI` is the exception: only `x` is an operand. Its first auxiliary port leads to a `PAIR` of branches. If `x` is 0 the result is wired to the first branch and the second is erased; otherwise the reverse.

### 2.3 Differences from HVM2

* **Labels:** HVM2 has one `CON` and one `DUP`.
* **Numbers:** 60 bits here, 24 in HVM2.
* **Switch:** a node type in HVM2, which also passes the predecessor to the second branch; here an operator code that only selects.
* **`REF` meeting `DUP`:** expanded on demand here, not copied as an opaque reference.
* **IO:** HVM2 performs effects in a loop outside the reducer and passes strings as lists in the net. Buffers and the token replace both.

## 3. Implementation

Files: [pine.h](pine.h) (formats, API), [pine.c](pine.c) (engine), [main.c](main.c) (command-line runner), [test.c](test.c) (tests). The engine trusts compiler-produced images. The embedding API is not reentrant.

### 3.1 Memory layout

* **Port:** 64 bits, `val:48 | ext:12 | tag:4`.
* **Tags:** `VAR` (an auxiliary slot); nullary `ERA`, `NUM`, `BUF`, `TOK`, `REF` (payload in the upper 60 bits); binary `LAM`, `APP`, `DUP`, `SUP`, `PAIR`, `SELECT`, `CASE`, `OPR` (`val` = even slot address).
* **Extension:** fan label, operator, or data layout. `PAIR` (13) uses zero for products and 1 through 4095 for constructors. `CASE` (15) stores the alternative count. Both field and handler trees split at `count / 2`, with the remainder on the right. The root of a zero- or one-field payload is padded to two slots with `ERA`.
* **Dispatch:** `CASE` demands a pair at its principal port. Slot 0 supplies the alternatives; slot 1 receives the result. The selected lambda takes an untagged payload. Visible `PAIR`/`SELECT` subtrees are unpacked directly; suspended handlers use ordinary `APP` and `SELECT` wiring.
* **Memory:** one array of slots. A node is two adjacent slots, its auxiliary ports. Freed nodes form a LIFO free list. Slot 0 is the root.
* **Principal ports:** a side table records each binary agent and its peer for traversal from an auxiliary port.
* **Wires:** two auxiliary slots wired together hold each other's `VAR`.
* **Sizes:** `pine_cap` slots (default 2^28, touched lazily), plus a principal pair, a fan identity and a waiting stack entry per node. A single rewrite must fit in the available space, including all nodes allocated by a reference expansion or FFI call.
* **Direct entry:** For non-main definitions with two or more leading lambdas and no directly returned binder, the loader also builds a compact template: binder count, ordinary definition with those lambdas removed, then their input destinations in order. `enter` checks the complete `APP` chain against the waiting stack before consuming any frame. A partial or interrupted chain uses ordinary expansion. `PINE_PROFILE=1` reports `direct_calls` and `skipped_binders`. The avoided annihilations still count toward logical interactions and pipeline work, but require no separate reducer steps.
* **Tail reuse:** `tail_loop` recognizes two-argument `if n <= limit then base else self (n - delta) update` graphs with literal limit and delta, exactly the comparison and self-call redexes, and either a duplicated or exclusively routed accumulator. For a ready numeric counter on the recursive branch, `enter` keeps the wrapper, argument applications and caller result wire. Only the residual graph is instantiated, with fresh fan identities. `tail_reuses` counts these steps. Besides the three binders, logical work includes the counter DUP, two LT steps, EQ, SWI, PAIR/SELECT and SUB, plus one APP/LAM for exclusive routing. The ordinary entry handles the base case and all unsupported shapes.
* **Suspended calls:** direct-entry templates can replace an erased wrapper and one to three argument applications with a marked `APP` facing `REF` (one argument) or `PAIR` labelled with a 12-bit definition key (two or three). The marker is extension 4095; images already using that extension on `LAM` or `APP` retain ordinary calls. Countdown and native reduction targets keep their dedicated entry paths. Both schedulers inspect packed callees for purity and work selection. Strict argument evaluation restores the wrapper and waiting frames before installing its continuation. `PINE_PROFILE` counts `packed_calls` as a subset of `direct_calls` across workers. Set `PINE_PACK=0` to disable packing for comparison. See [Compacting suspended calls](../docs/src/optimization.md#compacting-suspended-calls).
* **Collection:** between rewrites, a non-moving mark-and-sweep collector follows auxiliary and principal connections from slot 0 and the waiting stack. This preserves the entire result during nested readback. It returns disconnected nodes to the free list and drops their buffer references without evaluating unused branches. Connected but undemanded nodes remain live.
* **Threshold:** the first collection normally occurs at 16,384 allocated nodes. The next full collection is due at the larger of twice the surviving node count plus 16,384 and one quarter of the node span reached so far. The latter prevents repeated scans of a mostly free heap after a large temporary allocation. Near the heap limit the collector uses half the remaining headroom. Reusing slots bounds arena growth but does not return touched pages to the OS.

### 3.2 Reduction

* **`wire(a, b)`** writes the other side into each `VAR` slot and updates the principal links of binary agents.
* **The loop** follows principal links from a requested result slot. It saves waiting nodes and resumes at the nearest one after each interaction. Readback descends into returned nodes, stopping at wires back to an exposed node.
* **Annihilation** wires the slots pairwise and frees both nodes. **Commutation** allocates four nodes, wires them and frees the two old ones.
* **Reading order:** within a rule, each slot is read just before it is wired, because an earlier wiring may have changed it.
* **Evaluation is demand-driven.** Active pairs outside the requested result do not have to reduce. The compiler does not insert activation lambdas around arguments or branches.

#### Parallel reduction

`PINE_WORKERS` sets a limit of 1 (default) to 32 POSIX threads including the
caller. No compiler or image changes are needed. From the project root:

```sh
PINE_WORKERS=8 PINE_PROFILE=1 ./PINE/pine examples/sharing.pine -s
PINE_WORKERS=8 opam exec -- perl examples/bench_percent.pl
```

With multiple workers, leave `PINE_SHARED` unset for automatic selection.
The caller starts alone. The first private dispatch (including a scalar
future) starts the private pool. Before that, a validated linear pipeline
or two strict regions meeting at the same single duplicator can start the
[shared pool](shared.h). The fan test requires a pure entry point, asynchronous
fans and a closed producer containing a reference. It never forces the producer.

For an IO entry point with asynchronous fans enabled, the caller can also
start the shared pool before sampling a private stream. Both operands of a
strict built-in operation must pass the bounded region walk and each must
contain a pure reference. A duplicator boundary additionally requires a
ready number or buffer, a pure reference, or an isolated pure producer.
World tokens, `PUSH`, `CALL` and impure references cannot cross the cut.
The IO continuation stays on the caller. This does not enable linear
pipelines for IO images.

`PINE_MODAL=1` enables an experimental retry inside shared lanes. If an
operand fails isolation, distribute one local `DUP` of a ready number or
buffer to its two reciprocal auxiliary wires, then check both operands
again. The retry skips frozen nodes and the current operator and stops
after 16 distributions. It does not relax purity checks or expose mutable
fans to another worker. Buffer duplication retains a reference. No
constructor snapshot encoder is enabled by this option. `PINE_PROFILE=1`
reports `modal_distributions` for the shared pool; a distribution need
not produce a promotion. Run `make -C PINE check-modal` from the repository
root for the focused admission test.

Two opt-in [constructor sharing experiments](modal.h) include this retry
and target the shared scheduler. Set the variable when running a rebuilt
executable. For example, with a native matrix benchmark:

```sh
PINE_WORKERS=4 PINE_MODAL=snapshot PINE_PROFILE=1 ./matrix_mult 128
PINE_WORKERS=4 PINE_MODAL=advance PINE_PROFILE=1 ./matrix_mult 128
```

* `snapshot` takes immutable snapshots of complete pair inputs at worker
   barriers. A snapshot can follow fans to numbers, ERA padding, previously
   saved handles and nested pairs. It rejects packed calls. Consumers open
   one layer at a time; duplication shares the handle.
* `advance` also checks a pair before the coordinator copies it. A failed
   scan identifies the first unresolved producer. For arithmetic or an
   application the coordinator can put the original fan back on the demand
   stack and request the blocked field through its outer fan. Ordinary
   labelled reduction runs before the retry. Otherwise the copies inherit
   a watch, which can defer a check but never authorizes a snapshot.

**Only use `advance` on controlled workloads where early field evaluation
is safe.** A blocked field need not be demanded by the program. Forcing it
can change termination, errors or effects. The cap of 65,536 requests is
not a bound on the work of one request. Neither mode is enabled by default.

A concrete counterexample is `twice (List.replicate n (spin n + n))`,
where `twice` tests for a nonempty list twice and `spin 100` recurses
forever. At `n = 100` the tag tests should return without evaluating
the head. With `PINE_SHARED=1` the current `advance` rule can enter that
loop. Purity and demand for the list itself are both insufficient. See
[field-path demand](../formalization/Pine/Demand.lean) for the pure
observation criterion, which the experimental scheduler does not enforce.

The coordinator writes the arena before publishing work. Workers only read
completed cells. Handles use the immortal buffer representation internally;
do not pass them to foreign code. The arena reserves 48 MiB, is released
when loading the next image, and falls back to ordinary copying on exhaustion.
The shared collection floor is eight nodes per saved cell, capped at
1,048,576 nodes and a quarter of `pine_cap`. Profile output reports this
floor, saved cells, barrier snapshots, incremental conversions, advances and
deferred checks. Unset `PINE_PROFILE` for timings.

One exception to this shared-first policy is a direct, pure self-recursive
call on the right of a strict operator with a ready byte buffer among its
arguments. In automatic mode this offer goes through the private scheduler
instead. This lets independent records from one input use separate heaps
and collect independently. The usual isolation and transfer checks still
apply; the buffer alone does not authorize dispatch.

The pool stays fixed for the rest of the run. `PINE_PROFILE=1` reports
`scheduler=0` for no pool, `1` for private heaps and `2` for the shared heap.

Native builds can batch verified unit countdowns for integer and float
addition and multiplication. The compiler supplies a reduction descriptor
for a generated mapper `f d`, `f n` or `f d n`, where `d` is unchanged and
`n` counts down. A dynamic prefix is demanded only on the recursive branch.
Integer chunks return modular partial sums or products. Float chunks write
mapped values into a bounded 4,096-port buffer (32 KiB per active reduction);
the caller combines them in source order without reassociation.
With ready inputs, 1,024 remaining iterations can
start the automatic asynchronous shared pool outside a sample or stream.
An existing shared pool accepts batches from 16 iterations. The caller
participates; workers take chunks when no graph lane is runnable. Chunk
size targets at least four iterations with at most eight chunks per worker
per batch or float window. Single-worker, private and small runs use a
serial scalar loop.

`PINE_PROFILE` reports `native_calls` (iterations submitted to shared
batches), `native_chunks` (all chunks executed) and `native_help` (chunks
taken by idle workers). These are separate from graph tasks, interactions
and `tail_reuses`; a batch advances the countdown frame once.

While the choice is still open, 64 consecutive expansions of the same
definition can trigger a stretch of sequential reduction. PINE skips
scheduler probes until a slice reaches 32,768 logical interactions or a different
reference is demanded, whichever comes first. Collection continues normally.
An active fold sample, a streaming reservation or a deep potential pipeline
keeps the scheduler watching. `serial_slices` counts these stretches, even
when later work starts a pool.

Force private heaps with `PINE_SHARED=0` or the shared heap with `PINE_SHARED=1`.
`PINE_QUADRATIC=1` selects private scheduling unless explicitly overridden.

In asynchronous mode a running lane can queue another strict operand when
both operands are isolated and contain pure references.
Recent reference expansions help keep the recursive side local. The parent
joins before consuming the result, reusing a busy lane, or stopping for GC.
`promotions` counts these nested handoffs. Connected operands still use the
outer scheduler and fan synchronization.

There are at most twice as many lanes as workers, capped at 32. A lane owns
the reducer stack, allocation credit and dynamic label namespace, even when
it moves between workers. Each worker takes ready lanes from its own bit set
first, then steals from its peers. At an unfinished join, a full window with
no completed child, or a busy fan, the lane saves its continuation. Under the
scheduler lock it checks again before registering as a waiter, so a result
published during suspension cannot be lost. The worker can take other work.
All child operands reconnect before the collector traces the outer roots.

The caller splits strict operands into regions of at most 128 nodes. A region
can end at a DUP output. If the producer is pure and isolated, its first
consumer claims it on demand. The opposite consumer can keep computing until
it needs that output, then suspends until publication or a paused claim. A number
or buffer is published directly. The two consumers own distinct references
to a dynamic buffer.

For a tagged constructor the owner copies the pair, retains ready buffers,
and registers a child DUP with the original fan identity for each suspended
field. Either consumer can claim a child on demand. The 128-entry registry
is compacted at coordinated stops. If the fields cannot be isolated or the
shape is unsupported, the owner uses a temporary output until the join.
If too many unresolved fans remain, the caller resumes the connected graph.

`pine_cap` bounds the entire graph. Heap pressure requests a coordinated stop
for collection. Interrupted claims can be retried on the partially reduced
graph. `PINE_ASYNC=0` restores the comparison policy: freeze all boundary
fans and stop each lane after at most 65,536 reducer steps per round.
`PINE_PROFILE=1` reports `rounds`, `fan_rounds` (rounds with boundaries),
`widest` (peak reserved lanes capped at worker count, not CPU utilization),
`claims`, `waits`, `scalars` (including buffers)
and `structures`. Claims may exceed publications when collection intervenes.
`constructors` counts structured results split into two handler chains;
`fields` counts child fans, not ready values. `deliveries` counts constructor
copies taken directly by the opposite consumer before a coordinated stop.
`suspensions` and `resumes` count saved and restored continuations; they
should match at shutdown. `steals` counts work taken from another worker's
ready set, including initial roots, not just migrated continuations.

At a coordinated collection the caller marks roots after all lanes have
returned their unused reservations. For pipelines with heaps spanning at
least 32,768 nodes, active lanes then sweep disjoint ranges of the same read-only
mark table. Only the owner of a range releases its dead buffer references.
Smaller heaps and collections outside a pipeline use the serial sweep.

Each range builds an ordinary free list in groups of up to 1,024 nodes.
A group head stores the tail in its second slot and the
count in the unused principal peer. The caller splices these lists onto the
front of the heap free list. A refill can then detach a whole group under
the scheduler lock without visiting each node. Group metadata is valid only
for that prefix and only until the next rendezvous. `refills` counts shared
reservation requests, `batched` counts nodes handed out in whole groups,
and `parallel_sweeps` counts collections using the worker pool.

#### Conditional demand and gated advancement

Before pushing a gated request the coordinator rechecks the tagged route,
reciprocal connections, outermost forwarding fan and final producer result
socket. Route validation has a separate 65536-visit limit. Shared worker
offers are suppressed until demand returns to the saved fan. A request
can leave a pending result (for example, a CASE after one call unfolds);
it does not promise a completed constructor or a bound on reduction work.

Gated work need not be a prefix of ordinary demand. In
`test/advance_order.opt`, compiled with transitions and run with four
workers and `PINE_SHARED=1`, input 98 returns 796 in both snapshot and
gated modes. Gated evaluates the last addition before the first guard;
snapshot reaches the guard first. At 100 the first guard loops, so
ordinary evaluation never reaches that addition. Use a process timeout
for that input. This is extra work, not a demonstrated change in result
or termination. The gate is experimental.

Serial and forced-private runs skip snapshot arena and case-site setup.
Automatic scheduling retains sites until the pool choice is known, then
stops tracking if it selects private workers. Ordinary fold profiling
remains available independently of the advancement gate.

Recursive matches include a conditional product pattern. The compiler
checks the base and recursive constructor wiring for a traversal that
distributes two fields into rebuilt structures and recurs on the second.
The runtime checks the pending calls and consumer sockets. To reach the
next shape it requires every preceding layer across all siblings; to use
a payload it also checks the current layer and a shared immutable opposite
operand for a strict paired fold. This check follows existing pairs and
forwarding fans only, with a 65536-visit budget. A short sibling, missing
tag or exhausted budget cannot establish the common prefix.

Set `OPTIMAL_MODAL_TRANSITIONS=1` when compiling with `--native`, then
run the generated executable with `PINE_PROFILE=1` for diagnostics.
`PINE_MODAL=advance` still profiles without enforcing the result.
`PINE_MODAL=gated` enforces a positive projection and a separate producer
check before pushing the request. It works without profiling. A binary
compiled without transition metadata falls back to `snapshot` in this mode.

**Experimental, for controlled pure workloads only.** The checks are not
a general guarantee of termination, effect safety or correct fan residuals.
Neither mode is enabled by default.

The compiler recognizes direct strict accumulator folds of up to three
arguments. It emits constructor guards and masks for fields used by the
strict update. At packed or direct entry the reducer binds guards to the
instantiated binary CASE nodes. Ordinary dispatch supplies the tags.
`entries` counts tracked calls, `hits` counts complete matches, `stops`
counts tag mismatches, and `fields` counts selected fields across hits.
Unresolved entries contribute neither hits nor stops. Each reducer tracks
one pending call; replacement, slot reuse, indirect sockets and work
transfers can lose coverage. No demand is inferred from a missing match.

With experimental advancement, `transition-hits-at-advance` samples the
global hit count at the first and last advances. These are timing markers,
not evidence about a particular request. Profiling adds shared counters;
do not use these builds to measure scheduler speed.

`projection` classifies the blocked path immediately before each
experimental advance. `direct` means the selected branch requires the
field even for an outer observation. `downstream` means the next waiting
case requires a result field which transfers to that input field.
`guarded` additionally follows a packed two-argument wrapper and checks
the constructor of its opposite operand through already exposed fans.
The compiler derives these masks from the templates, including strict
formatting and concatenation. No diagnostic evaluation is needed.

`recursive` follows strict calls and selected fields forwarded directly or
through a recursive constructor rebuild. Each transition consumes an actual
tagged edge of the failed scan (at most 512). The reducer uses a bounded
case-site cache and at most one pending consumer beyond the producer.
Unsupported paths or missing entries count as `unknown`. A recursive
result behind an unresolved case is not assumed to have a particular tag.

In `gated`, unknowns fall back to ordinary reduction. `vetoed` counts
positive matches rejected by the bounded producer-input check, including
tokens, unclassified calls and exhaustion. It inspects both switch arms,
not just the one that would be selected. Subtract vetoes from the sum
of the four positive categories to obtain actual advances. Snapshotting
of already completed data does not require an advance.

### Linear channels

In asynchronous shared mode, PINE samples demand as a deep stack unwinds.
The first sample never starts a pipeline. Another sample requires the stack
to grow by at least 64 entries from a low point, reach at least 128 entries,
then retreat by more than 16 entries to a two-way match meeting a pair.
After at least 4,096 interactions between samples, PINE allows one extra
stage per 3,584 interactions, capped by the worker count and one stage per
128 consecutive two-way matches. Leading operators stay on the consumer side.
Fewer than two stages means ordinary reduction. The width stays fixed for
the lifetime of a pipeline, including across collections.

PINE checks that cutting the chain into stages leaves no other wires
between the regions. This path is limited to
pure entries and images whose operators are integer addition, subtraction,
multiplication, equality, less-than and switches. Set `PINE_LINEAR=0` to
disable it without disabling fan publication or recursive promotion.

Each channel holds at most 16 list cells. On publication the producer
keeps the tail and removes the constructor and its isolated head from its
region. The queue owns them until the consumer adopts them. Full and empty
queues suspend lanes. An early result
cancels the other stages. An unrecognized cell reconnects the graph in FIFO
order and disables further attempts for that run.

By default each logical stage collects its own region between rewrites when
its reservation runs low. It traces the output, incoming endpoint and saved
demand stack, then recycles unreachable nodes without stopping other stages.
The first budget adds 16,384 nodes to the initial region size; later budgets
allow twice the surviving population plus 16,384. The region follows the
lane across worker steals. Free nodes remain reserved until the lanes stop.

Shared heap pressure still triggers coordinated collection, which also traces
queued cells and channel endpoints. Regions are rebuilt on restart. A pipeline
can reserve 262,144 nodes of extra headroom, subject to the heap cap.
Set `PINE_LOCAL_GC=0` to use only coordinated collection. Heaps configured
above 2^31 nodes also use that path because regional indices reserve a mark bit.

With profiling, `pipelines` counts launches, `transfers` counts enqueued
constructors including empty lists, `pipe_collections` counts coordinated
collections and `pipe_fallbacks` counts unsupported results. `region_collections`
and `region_reclaimed` sum local sweeps and nodes recovered across stages.
`region_traced` sums live nodes marked by those sweeps. A node that survives
three sweeps contributes three visits. Free slots and ownership transfers
do not count as visits.
`stages` and `sample_work` report the last launch's width and measured interactions.
No pipeline profile line is printed when none launched.

```sh
_build/default/bin/main.exe --fold off examples/fan_parallel.opt _build/fan_parallel.pine
PINE_SHARED=1 PINE_WORKERS=8 PINE_PROFILE=1 ./PINE/pine _build/fan_parallel.pine -s
_build/default/bin/main.exe --fold off examples/shared_list.opt _build/shared_list.pine
PINE_SHARED=1 PINE_WORKERS=2 PINE_PROFILE=1 ./PINE/pine _build/shared_list.pine -s
```

The remainder of this section describes the private-heap scheduler.
While following the first operand of a demanded strict builtin, the reducer
can offer the other operand to an idle worker. The [scheduler](parallel.h)
looks for a component of at most 128 nodes that contains a reference and has
only one connection to the caller. It may first distribute available numbers
or buffers through fans and reduce ready index arithmetic feeding a fan.
It never follows both arms of a switch speculatively. References that can
reach `PUSH`, `CALL` or a world token are excluded transitively. Custom pure
operators can run inside a worker and must be thread-safe.

Each handoff relocates the component into a queue entry **once** and frees
the source nodes. A worker steals the entry, restores its wires and fan
identities in its own arena, and returns a number or buffer at the join.
An ordinary handoff cannot cross a shared producer. The private scheduler
also supports the single scalar fan boundary described below.
Failed searches back off separately for each strict builtin. After 32 attempts
without a handoff, the reducer probes that builtin at most once per 256 reference
expansions. A cheap streaming sample also pauses probing for 256 expansions.
This leaves workers available for later phases after a serial setup. A successful
handoff or expensive sample restores the normal search rate.
This requires well-formed nets whose demanded strict operands produce scalar
values. The scheduler does not distribute arbitrary active pairs.

When writing an image, OptML infers scalar demand for up to 16 arguments.
The wrapper's erased input carries `ERA | 16` for a strict binary pair,
`ERA | 32` for unary demand, or `ERA | 64 | (mask << 8)` with bit zero for
the first argument. Plain `ERA` remains valid. Demand is checked against
the actual application spine before forcing any input. For multiple strict
positions the wrapper can suspend on one argument, keeping its index and
the optional join index until the call resumes. Existing streams and active
samples take priority. Binary calls with a parallel budget keep ordinary
entry unless a split succeeds.
On a saturated call with two independent, pure, reference-bearing arguments,
the scheduler can send the second argument to a worker before expanding the
callee. The wrapper temporarily demands the first strict argument, then resumes
the ordinary application with both results. Partial calls stay lazy.

Each task owns its slots, free list, demand stack and collector. `pine_cap`
is per arena. There are no cross-heap wires or global collection pauses.
If a worker reaches an unfinished join or a full stream window, it saves
the demand and returns to the pool. Completion queues the continuation,
which can resume on a different thread. The caller still waits at its own
joins. `PINE_PROFILE=1` reports worker `suspensions` separately from handoffs.
Definitions and literals are immutable. Dynamic buffers use atomic reference
counts; to avoid contention, a handoff can copy up to 1 MiB of shared buffer
payload. Larger buffers stay shared. The IO stack stays with the caller.

**Shared scalar demand.** If ordinary isolation fails, a bounded search
follows the local operand through strict builtins and proven unary calls.
When this path reaches a fan, the other operand may move if it is pure,
contains a reference and has no remaining connection besides the join and
the opposite fan output. The owner replaces the fan with a publication
operator. The remote graph gets a task-local future handle (runtime tag 7),
not an address into the owner's heap. A handle cannot be transferred again.

The owner already needs the scalar, so no extra producer is started. If the
consumer arrives first, it suspends until publication. The task descriptor
holds the result until the join, including a buffer reference even if the
consumer discards its input. The profile counts these handoffs as `futures`,
a subset of `tasks`. A future need not cause a suspension. Unproven demand,
multiple crossing wires and shared constructor graphs still fall back.

Balanced splits divide the remaining worker budget between the branches.
Joining an ordinary task returns its budget to the caller and its descriptor
to a shared pool. Later phases can therefore split again.

For a strict fold such as `head - fold tail` or `fold tail - head`, the
scheduler can instead stream independent mapped heads to workers while the
caller follows the tail. When two closed operands lead to different definitions,
it samples the left one locally. If the same operator and ordered pair of
definition references recur within the first 32 reference expansions, the
left operand may be the recursive fold. The scheduler switches once to
sampling the right operand of that nested operation. This is a cost heuristic,
not a substitute for the isolation checks. The `FLIP` bit preserves arithmetic
order when the demand order changes, even for subtraction.

A sample costing at least 32 expansions enables streaming for that operator.
At most N-1 tasks are outstanding with N workers. When the window fills,
the caller can reuse any completed task descriptor, so a slow early item
does not stall later work. Each result goes to its original operand slot;
demanded joins still wait for that particular operand. Once the stream drains, the
caller regains its pre-stream budget. The cumulative `tasks` count can thus
greatly exceed the number of workers.
The fold itself still retains its pending operators until it reaches the end.

**Nested strict folds.** With at least three workers available, the scheduler
also looks one strict operation ahead. In `left - (map key - right)`, it can
send `map key` to a worker before descending `left`. Both inner operands must
be applications and both operations must have the same strict opcode. A gap
of at least 32 reference expansions between candidates enables the search.
An isolated, pure mapper can then run while the caller walks the tree. No
associativity assumption is needed: the two subtractions keep their order.

To expose an argument, the scheduler can distribute a ready number along a
bounded chain of fans. For an add, subtract or multiply with a numeric second
operand, a superposition at the input and a duplicator at the output can be
split into two operations only when their full dynamic identities match.
This combines commutation, numeric duplication and fan annihilation. The
ordinary 128-node isolation check still applies before each transfer.

**Recursive branch jobs.** Before sending just `map key`, the scheduler
tries to send the entire inner operation `map key - right`. The pure call
on the right must accept a small tree as its last argument. PINE normally
copies at most 32 nodes of exposed products, tagged constructors and numbers,
requiring at least two constructors with fields. It follows duplicator
outputs to closed data. For numeric arithmetic over a superposition it
projects only along matching dynamic fan identities. It never expands a
reference to discover a field. The complete job must pass the usual cut
check; otherwise PINE discards the copy and tries the mapper alone.

With a budget of at least eight workers and room in the stream, PINE can
lend one slot to a branch job. That job may use the full 128-node cut
budget, including the surrounding call. The helper can split off a closed
inner operation calling the same traversal while it descends the other
side. Its child runs sequentially. The parent can suspend at the join;
the stream regains its slot when it collects or recycles the parent job.
Only one branch per stream can hold this extra slot at a time.

`subtrees` counts branch jobs that entered the transferred callee;
`subtree_calls` counts further expansions across parent and child, including
empty children. `subtree_splits` counts child jobs that entered that callee.

Sibling results need not be demanded in reverse submission order. The caller
joins by destination slot and keeps the other jobs available across partial
joins. `peak_workers` in a private profile counts the maximum number of
helpers simultaneously processing jobs, excluding the caller and queued work.

`PINE_QUADRATIC=1` selects an experimental alternative inspired by
[motor-retium](https://github.com/etiamz/motor-retium#parallel-reduction).
It replaces streaming and strict-call forks with deferred builtin operands.
Evaluating a deferred operand inline adds the remaining queue length to a
counter. On insertion with `n` candidates, if the counter reaches `n*n`,
the oldest candidate is tried and the counter resets. The normal ownership
and purity checks still apply. A long fold can descend without accumulating
enough bypasses, so this policy is not the default.

Try [map_parallel.opt](../examples/map_parallel.opt) from the project root:

```sh
_build/default/bin/main.exe examples/map_parallel.opt /tmp/map_parallel.pine
PINE_WORKERS=8 PINE_PROFILE=1 ./PINE/pine /tmp/map_parallel.pine -s
```

This is a demand optimization, not an eager list traversal. The `last_or`
consumer in [map.opt](../examples/map.opt) only needs the last mapped value.
Shared dependencies can also prevent handoffs. Use one worker for small
programs where thread startup dominates.

### 3.3 Definitions

A definition is stored as a template: its node slots, a root port and its redexes, with nodes numbered locally. Expansion relocates the nodes, records the principal connections and wires the root to the requesting port. Each distinct fan label in one expansion gets a fresh runtime identity. Repeated labels in that expansion denote descendants of the same fan, including those produced by static commutation. Independent fan sites in one definition must use distinct labels. Commutation copies the identity; separate expansions never share it.

### 3.4 Operators

* **Waiting:** when `x` arrives and slot 0 already holds a value, the result is computed and wired to whatever slot 1 is connected to, and the node is freed. Otherwise `x` is stored in slot 0 and the node turns round: its port, with the `FLIP` bit set, is wired to whatever slot 0 was connected to, so `y` will arrive at the principal port.
* **`SWI`** allocates one `SELECT` holding the result wire in one slot and `ERA` in the other, and lets it annihilate with the `PAIR` of branches.

### 3.5 Buffers

A `BUF` port holds a pointer to a heap block with a reference count, a length and the bytes. Being copied by a binary node adds a reference; vanishing against another nullary agent drops one; operators and foreign functions drop the references they consume. The block is freed at zero. Buffer literals from the image are never freed.

### Custom operators

The default Makefile enables Optimal's pure operators. To build standalone
without them, run `make -B EXTENSIONS= pine`. A different extension header
can be selected with `make -B EXTENSIONS="path/operators.h path/operators.def" pine`.

The header defines inline functions of type `port (port, port)` and sets
`PINE_OPERATOR_LIST` to the name of a repeatable X-macro include. The
[operator list](../runtime/operators.def) supplies both C dispatch and the
compiler's [generated registry](../runtime/operators.ml.in). For example:

```c
BUILTIN(GET, 20, String, Int, Int)
CUSTOM(STRCMP, 64, String, String, Int, string_compare)
```

Fields are name, stable opcode, left type, right type, result type and
(for a custom operator) C function. Use `Int` or `String`, or `Ignored` for
the second operand of a unary function. Codes 64 through 2047 are available;
the next bit is reserved for operand reversal. Keep codes and signatures
compatible across images and runtimes. The reducer supplies arguments in
source order. Consume each buffer reference exactly once, by dropping it
or returning it. Do not perform effects or use the IO argument stack.

Add the corresponding `external` declaration to the library. For reference
evaluation and constant folding, add semantics in `Primitive.native` too.
Unknown implementations stay in the graph during folding. Rebuild both
compiler and runtime after registry changes.

### 3.6 IO

* **Start:** `pine_run` applies `main` to the token, with the result wired to the root slot.
* **`PUSH`** stores its value in an argument array of 16 entries.
* **`CALL`** runs `pine_ffi[n]` on that array, clears it, and returns a new `PAIR` node holding the token and the function's result.
* **Ordering:** an effect happens during reduction, as soon as its operator has both the token and its other operand. There is one token, so effects cannot overlap, and their order is fixed by how the program threads the token.
* **Foreign functions:** `pine_ffi` has 64 entries, and an embedder may fill the free ones. A function owns its buffer arguments and must drop them.

| Number | Function | Arguments | Result |
| :---: | :--- | :--- | :--- |
| 0 | write | file descriptor, buffer | bytes written |
| 1 | read | file descriptor, maximum length | buffer |
| 2 | open | path, flags (raw OS values) | file descriptor |
| 3 | close | file descriptor | 0 or -1 |

## 4. Compiler interface: the image

A compiler hands the runtime an *image*: a flat array of 64-bit words in host byte order.

```text
image = ndefs nbufs buf* def*
buf   = len bytes               (bytes padded to a multiple of 8)
def   = nnodes nredexes root slots[2 * nnodes] redexes[2 * nredexes]
```

* **`main`** is def 0. It is applied to the world token, and its result is the program's result.
* **Ports** are built with the encoders in [pine.h](pine.h): `PINE_NOD(tag, ext, n)` is the principal port of local node `n`, `PINE_VAR(n, s)` is slot `s` of node `n`, and `PINE_NUM`, `PINE_REF`, `PINE_BUF` take a value, a def number and a buffer number.
* **Rules the compiler must keep:** each node's principal port appears exactly once (in a slot, as the root, or in a redex); two slots wired together each hold the other's `PINE_VAR`; neither side of a redex is a `PINE_VAR`.

There are two ways to run an image:

* **As a file:** `pine image` prints the result; a second argument `-s` adds the aggregate interaction count and elapsed wall time.
* **Linked in:** compile [pine.c](pine.c) with `-pthread`, then call `pine_load(image)` and `pine_run()` on the same thread. `pine_show` prints a result, `pine_cap` sets the memory size before loading, `pine_itrs` counts interactions and `pine_tasks` reports handoffs in the last run. The embedding API is not reentrant. Results belong to the loaded image. Loading another image releases the previous graph, its buffer references, literals and definitions.

Example, using the shorthand macros of [test.c](test.c):

```c
Port image[] = { 1, 0,      // one def, no buffers:  λw. (2 + 3) * 7
    3, 1, C(0),             // 3 nodes, 1 redex, root = node 0
    ERA, V(2, 1),           // node 0: λw. body, with w unused
    I(3), O(MUL, 2),        // node 1: + 3, result to node 2
    I(7), V(0, 1),          // node 2: * 7, result to the body
    I(2), O(ADD, 1) };      // redex: 2 meets node 1
```

There is no text assembler yet.

## 5. Tests and measurements

`make && ./test` builds everything and runs the hand-assembled images.

| Test | Program | Exercises | Interactions |
| :--- | :--- | :--- | ---: |
| `arith` | (2 + 3) * 7 | operators | 4 |
| `copy` | duplicate λx. x and apply both copies | commutation, annihilation | 6 |
| `residual` | read back a pair | exposed ports | 3 |
| `sum` | 1 + … + 10^6 by recursion | references, switch, waiting operators | 11,000,009 |
| `pow2` | 2^24 by double recursion | the same, as a benchmark | 301,989,879 |
| `bufs` | length of a buffer joined to itself | buffer literal, copy, `CAT`, `LEN` | 5 |
| `gc` | nested FFI result on a 128-slot heap | shared buffer, collection during readback, image reload | 4 |
| `io` | write "hello" to stdout | token, `PUSH`, `CALL` | 5 |
| `shared` | `(x * 2) + (x * 3)` for one recursive tree | indirect sharing, 1 and 4 workers | 73,724 / 73,721 |
| `strings` | length of a tree of concatenations | 4 workers, 256-slot heaps, garbage collection | 73,717 |

Each demanded rewrite or reference expansion counts once. `PINE_PROFILE=1`
reports the slot high-water mark, collection count, total nodes reclaimed by
collection, expansions and fan crossings by static site. In parallel mode
`slots` is the caller's high-water mark, `total_slots` sums the per-worker
high-water marks, and `tasks` counts successful handoffs. The other counters
include all workers. A join can save an operator reversal interaction.
`fresh` counts new fan identities, not copies from commutation. A fan-fan
commutation contributes to the counters of both participants.


## References
 - [HVM2](https://github.com/HigherOrderCO/HVM2)