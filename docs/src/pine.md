# PINE runtime

The [interaction rules](polarity.md) say what to do when two agents meet.
The **Polarized Interaction Net Engine** (PINE) starts with the result and
works backwards. A duplicator can share a computation that has not finished
yet. Once a value is complete, it can be cheaper to share an immutable
representation than to keep copying its graph.

Consider two consumers of the same list. Both might need to know whether
the list is empty, but neither might need its first element. PINE must
distinguish three questions:

* **Demand:** which observations does the result require?
* **Readiness:** which values can be shared without further evaluation?
* **Ownership:** which parts of the graph can different workers rewrite safely?

A positive answer to one question does not settle the other two. In
particular, discovering an unfinished field while looking for shareable
data is not permission to evaluate it.

## From image to arena

The standalone runner reads a `.pine` file. A `--native` executable embeds
the graph alongside generated C and tables describing how demand passes
through eligible definitions. Both use `pine_load` to load definitions and
literal buffers. A definition contains a root, pairs of auxiliary slots
and a list of principal connections. Its node numbers are local. The
compiler has already chosen the polarized tags; the loader does not infer
directions or reconstruct an expression tree.

In `PINE/pine.c`, a port is a 64-bit word. Its low four bits identify the
tag. The rest depends on what the port names:

| Port | Remaining bits |
| --- | --- |
| `NUM` or `REF` | 60-bit payload or definition number |
| `BUF` | Aligned address with the low bits used for the tag |
| `VAR` | Slot index starting at bit 16 |
| Binary principal | 12-bit extension, then a 48-bit slot address whose low bit is zero |

Node `n` occupies two adjacent words in `mem`, at `2*n` and `2*n+1`.
Each contains the port at the far end of that auxiliary wire. If slots
6 and 11 meet, `mem[6]` names slot 11 and `mem[11]` names slot 6. The
principal connection lives in a separate `links` table indexed by node.
From either slot, integer division by two finds the agent and its peer.
Slot zero holds the root. A separate `identity` table lets a fan keep a
full dynamic identity without enlarging every port. A `DUP` and a `SUP`
with the same identity annihilate; different identities commute. Neither
the slot address nor the compact label alone identifies a dynamic fan.

For ordinary `REF` expansion, `instantiate` allocates a batch of nodes, taking
recycled slots first. A relocation table maps the template's node numbers
to this instance's addresses. PINE relocates the two slots of each node
together and records principal connections. A per-expansion stamp lets
all occurrences of a label share one fresh identity without clearing a
table of every possible label on each call. Recursion therefore allocates
the next instance only when needed.

### Direct function entry

Consider `subtract 49 7`. In addition to the two arguments, a compiled
reference normally has an erased wrapper argument. Ordinary expansion
would allocate three leading `LAM` nodes only to annihilate each against
an `APP` already on the demand path.

At load time PINE prepares a second, compact template for eligible
definitions. It removes the leading lambdas, renumbers the remaining
nodes and saves the destination of each argument. At run time `enter`
checks that every required application is both on the demand stack and
connected to the preceding application. Only then does it instantiate
the body, wire the arguments in order, and connect the result to the
outermost caller. This does not force any argument. The body still gets
fresh fan identities, just as in ordinary expansion.

For `let partial = subtract 49`, a missing application means a lambda
must survive. PINE keeps the original definition for this case, for
interrupted paths such as a duplicator, and for bodies that return a
binder directly. The extra template costs memory per eligible definition,
not per invocation. The serialized image stays the same.

The loader can also **pack a suspended call** in a direct-entry template.
One marked `APP` represents the wrapper and one to three applications. Its
peer is a `REF` or a `PAIR` carrying the callee key. That pair represents a
call, not completed data. If the image already uses the reserved extension
4095 on `LAM` or `APP`, the loader leaves calls unpacked.

`PINE_PROFILE=1` reports `packed_calls` as a subset of `direct_calls`.
`skipped_binders` counts avoided lambda allocations and annihilations.
Logical interaction totals still include those annihilations.

### Reusing a tail-call frame

Consider a function that builds a list without inspecting its initial tail:

```optml
def build (n: int) (xs: list): list =
    if n <= 0 then xs else build (n - 1) (Cons 7 xs)
```

Direct entry already avoids allocating the three leading lambdas. But the
recursive branch would still construct three applications for the next
call, test the counter, and return the next result unchanged. For a
recognized countdown loop PINE keeps those application nodes instead.

The loader checks the actual wires: the comparison must select a saturated
self-call, the updated counter must feed its first argument, and the call's
result must go straight to the selected branch. It prepares a smaller
template for the remaining work. Here that includes building `Cons 7 xs`.
The runtime can reuse the demanded application chain because it owns the
three frames, not because it owns `xs`. The previous list remains live.

On a recursive step with a ready numeric counter, PINE connects the old
accumulator to the new fragment, replaces the two arguments in place,
and puts the same application back on the demand stack. The result wire
stays connected to the original caller. Each step returns to the reducer,
so collection and scheduling can still interrupt a long loop. The exit
branch and any unrecognized or suspended control use ordinary entry.

`PINE_PROFILE=1` reports these steps as `tail_reuses`. Reuse by itself
does not force a list or any of its fields. With [inferred scalar demand](optimization.md#inferring-demand),
PINE can also retain one forwarded argument before the counter and force a
strict accumulator between iterations, even when its update calls another
function. On a reducer with a single-worker budget, a ready number and a
verified chain of arithmetic operations with literal right operands can be
updated directly. Neither path requires native compilation.

For a saturated call with multiple strict scalar inputs, the wrapper can
temporarily demand a suspended input. Its continuation records the argument
position and any worker join. With two isolated computations a private
worker can evaluate the second while the caller evaluates the first, even
when earlier parameters are lazy. The ordinary demand stack keeps the
remaining frames live. Partial calls do not take this path.

## Following demand

`pine_run` applies definition zero to the world token and requests the
result at the root. Pure programs discard the token. IO operations pass it
along on the caller, which preserves effect order even when workers finish
pure computations out of order.

`demand` in `PINE/scheduler.h` follows a
requested slot back to its producer, stacking the agents waiting for an
answer. `reduce_loop` rewrites the exposed pair and resumes at the nearest
waiting agent. It does not drain a global queue of all active pairs.

An ordinary arithmetic operator needs both operands. If only one is ready,
the reducer saves it and turns the principal port towards the other operand,
remembering their order for operations such as subtraction. `SWI` is different:
it demands only the selector. A `CASE` needs the constructor tag to select
a handler, not every field of the constructor. Running both arms or forcing
every field could make a terminating program diverge.

For example, suppose `spin 100` loops forever. Testing whether
`List.replicate 100 (spin 100)` is empty twice can still terminate. Sharing
the list makes the tag useful twice; it does not make the head necessary.

## Choosing a scheduler

Reduction starts on the caller. `PINE_WORKERS` sets a budget of 1 to 32
threads, **four by default**, including the caller. With one worker PINE
skips pool selection and snapshot tracking. With more, it delays starting
helpers until it finds work it can hand off. Many small programs finish
without starting a pool.

```mermaid
flowchart TD
    Start[Caller follows demand] --> Budget{More than one worker?}
    Budget -->|No| Serial[Reduce on caller]
    Budget -->|Yes| Probe{First eligible handoff}
    Probe -->|Independent job or scalar future| Private[Start private pool]
    Probe -->|Shared cut, pipeline or native batch| Shared[Start shared pool]
    Probe -->|None yet| Step[Continue on caller]
    Step -->|More work| Probe
    Step -->|Result ready| Done[Finish without a pool]
```

The choice is made once per run. A private task never migrates into the
shared graph, nor does a shared lane acquire a private heap. Until the
choice is made, native execution records potential consumer sites. Selecting
the private pool switches that tracking off.

| Work discovered | Implementation | How the result returns |
| --- | --- | --- |
| No suitable split | Sequential loop in `pine.c` | The waiting agent resumes directly. |
| Closed strict operand or scalar future | Private arenas in `parallel.h` | A job returns a scalar or buffer to its destination slot. |
| Shared cut, linear pipeline or native batch | Shared pool in `shared.h` | Lanes publish through fans or channels; native chunks return partial results. |

While the choice is open, repeated expansion of one definition can make
PINE skip scheduler probes for a bounded stretch. Collection continues. A
different reference or the end of the slice brings the probes back, so a
long sequential setup can still lead to a parallel fold. `serial_slices`
counts these stretches, not the number of runs that stayed sequential.

## Mapping a tree

Here is one way the private pool can be selected. For a tree node,
`fold_map` combines the result from the left subtree with
the mapped entry and the result from the right subtree. With addition the
demanded expression looks like `left + (transform key + right)`. Waiting
until `left` returns to start `transform key` wastes an opportunity: the
caller could be walking down the tree while a worker computes that value.

PINE looks inside the second addition. If the mapper is independent, it
can hand it to a private worker early. Several ancestors can have jobs in
flight at once. Results go back to the operation that requested them, even
when a sibling finishes first. This changes the schedule, not the expression:
it also works for subtraction.

If the right subtree is already available as a small tree of constructors
and numbers, PINE can send the entire `transform key + right` expression.
The helper then descends the right subtree and combines its results while
the caller continues down the left. Normally the copy is limited to 32 data
nodes, not 32 keys: constructor wiring takes space too.

With at least eight workers, the caller can lend one spare job slot to a
helper. That branch can be larger, up to 128 nodes including the call. The
helper can then hand off a smaller branch of the same traversal and keep
working on its sibling. If the child finishes later, the helper can suspend
the parent job and take other work. The child cannot split again.

PINE does not force a suspended field just to create a job. When a branch
cannot be transferred, the mapper alone may still run on a helper. Cheap
callbacks may not justify any handoffs, and a general `foldr` whose step
depends on the accumulator need not expose this pattern at all.

## Shared graph reduction

Shared workers use one arena, but they do not all rewrite the same nodes.
The caller identifies regions with separate mutable wiring. A fan on the
boundary is a synchronization point: only one worker at a time may reduce
the producer behind it.

An IO program can also start shared workers for pure computations. For
example, before writing `report left ++ report right`, the caller can
evaluate the two reports concurrently. PINE checks both strict operands
and the producers behind any shared duplicators. The world token and IO
operations stay on the caller, and concatenation preserves the original
order even when the right report finishes first. Each report may invoke
native scalar functions; the scheduler splits the surrounding graph, not
the recursive calls inside generated C.

### Publishing a shared result

Consider `left xs - right xs`. Both results are needed, but neither side
owns the whole graph: `xs` may be a list shared through a duplicator.
With the shared pool, PINE can give each side its own
worker in the same graph. It stops the region walk at the two outputs of
the duplicator. Each consumer can update its own wire. If the producer is
pure and has no other connection to the surrounding graph, the first worker
to demand it claims the fan. If neither worker needs it, it stays unevaluated.

For a number or buffer, the owner publishes the result and wakes the other
consumer if it is waiting. The workers can then continue independently.
This matters particularly when the shared value is needed **before** two
expensive calculations, as in `examples/fan_parallel.opt`. No unrelated
worker needs to stop for that publication.

Now consider a list. In `examples/shared_list.opt`, two checksums traverse
the same 64 elements with different seeds. The first worker to expose
`Next x rest` sees a tagged `PAIR` with `x` and `rest` in its two slots.
PINE copies the pair and preserves its constructor tag,
not the computation that produces the rest of the list.

If `x` is already a number, both handlers receive it directly. A suspended
`rest` gets a new duplicator with the original fan identity, one output
for each handler. Both workers can now proceed. Whichever reaches `rest`
first can claim that duplicator and publish the next constructor in turn.
The faster worker need not wait for the slower one at every element, and
neither needs to evaluate a field that both handlers ignore.

The shortcut requires the fields to be separable. If they still depend on
each other, or the value is not a recognized constructor, PINE keeps the
second output on a temporary wire until the caller can reconnect it safely.

### Gated advancement

Publication lets workers share a producer. **Gated advancement** addresses
a different cost: the coordinator may be about to copy a pair whose fields
are almost ready. Can it finish useful work first and share the result
instead? The answer depends on the consumer, not just on the producer.

At a worker barrier, the coordinator can snapshot complete pair inputs.
The scan follows forwarding fans and accepts numbers, empty padding, saved
handles and nested data pairs. It does not run a suspended call. A successful
scan stores tagged cells in an immutable arena. Duplicating a handle shares
those cells; a consumer opens one layer at a time. A failed scan rolls back
partial allocation.

Native compilation adds a second opportunity: immediately before a `DUP`
copies a `PAIR`, the shared coordinator can check that pair again. The
standalone graph runner has no compiled demand transitions, so it can take
barrier snapshots but cannot advance a blocked producer.

```mermaid
flowchart TD
     Copy[Coordinator reaches DUP and PAIR] --> Check{Scan due and space available?}
     Check -->|No| Ordinary[Ordinary graph reduction]
     Check -->|Yes| Scan{Complete data?}
     Scan -->|Yes| Share[Share immutable handle]
     Scan -->|No| Eligible{Eligible blocker and budget?}
     Eligible -->|No| Ordinary
     Eligible -->|Yes| Demand{Required by a live consumer?}
     Demand -->|Unknown| Ordinary
     Demand -->|Yes| Route{Route and producer checks pass?}
     Route -->|No| Ordinary
     Route -->|Yes| Save[Save fan and request blocked field]
     Save --> Reduce[Follow ordinary labelled reduction]
     Reduce -->|Return to saved fan| Copy
```

The gate combines three kinds of evidence:

1. **Consumer demand.** The compiler derives transitions from graph
    templates once, before generating C. As ordinary reduction exposes
    calls and `CASE` sites, the coordinator checks whether the waiting
    consumer requires the blocked path. A strict update may require a field
    directly, or a later consumer may require it through a wrapper or a
    recursive reconstruction. A missing match supplies no evidence.
2. **Physical route.** The coordinator checks the actual tags, field sides,
    reciprocal wires, forwarding fan and producer result socket. Recognizing
    the right function is not enough to identify the right invocation.
3. **Producer inputs.** A separate bounded walk checks the inputs of a
    pending application or arithmetic operation. A positive consumer match
    can still be vetoed. Unsupported inputs or exhausted search budgets
    leave ordinary reduction in charge.

For example, a fold multiplying corresponding elements of two lists may
stop when either list ends. Knowing that the first list has a head does
not establish demand for its value. The corresponding constructor on the
other side must also be known, and the fold must require the product.
These checks use constructor tags and graph wiring, not list names.

On admission, the coordinator saves the original fan on the waiting stack
and follows the request. It does not start a nested advance or offer more
shared work during that request. Unfolding a call may expose only a pending
`CASE`, so returning to the fan is **not** proof that the pair is ready.
The coordinator checks again. A watch can defer another scan while a
blocker is unchanged; it can never certify a value or authorize evaluation.

Advancement can reorder required work. It need not reproduce the exact
prefix of a sequential trace. The limit of 65,536 admissions per loaded
image bounds requests, not the running time of an individual request.

### Suspending a reduction

A lane is a reduction in progress, not a thread. Suppose one lane is waiting
for `left xs` to publish a field, while another has queued a mapped element.
The waiting lane saves its path through the graph. Its worker can now take
that element from another worker's queue. When the field becomes available,
any worker can resume the first lane at the saved demand. This is **work
stealing**: workers look for ready reductions, not arbitrary graph nodes.

The same mechanism applies when a strict operator needs an unfinished
operand. A lane can queue an operand only after checking that both sides
are isolated and contain pure references. A bounded pool limits outstanding
work. Stealing cannot by itself make a connected graph separable.

Each lane takes batches of nodes from one heap and recycles nodes locally.
If isolation fails, a lane can distribute a ready number or buffer through
a local duplicator and retry. Frozen nodes and the current operator are
excluded. This bounded retry does not force a producer or bypass the purity
check.

### Pipelines and native batches

When a deep chain of two-way matches unwinds, PINE samples the work between
matches. If there is enough work and the cuts leave no other wires between
stages, it can form a **pipeline**. This requires a pure entry point and a
restricted set of integer operators. A deep stack alone is not enough.

Each channel holds up to 16 cells. The producer keeps the tail and transfers
the constructor and its isolated head to the queue. The consumer takes
ownership on receipt. Full or empty queues suspend lanes. An early result
cancels the other stages; an unrecognized cell causes PINE to reconnect
the graph in queue order and resume ordinary reduction.

Some `--native` countdown reductions can use the shared pool without
creating graph tasks for every iteration. Workers take chunks of mapping
work when no graph lane is ready. Integer sums and products combine modular
partial results. For floating-point reductions the workers compute mapped
values, but the caller combines them in source order to avoid reassociation.

## Private heap reduction

Private workers share results, not mutable graph nodes. They use strict
operand demand and scalar futures, **not** the shared coordinator's
[gated advancement](#gated-advancement). For a demanded strict operator,
both operands are needed. While following one, the caller may offer the
other to a worker. The candidate must
contain a reference and fit within the 128-node search bound. Normally its
only connection to the caller is the result. References that can reach token operations
are excluded transitively. A conditional does not license evaluation of
both alternatives.

```mermaid
flowchart TD
    Demand[Demanded strict operator] --> Check{Isolated eligible operand?}
    Check -->|No| Fan{Eligible scalar fan?}
    Fan -->|No| Open{Pool choice still open?}
    Open -->|Yes| Shared[May try shared fan cut]
    Shared -->|Cut accepted| Pool[Start shared pool]
    Shared -->|Not accepted| Local[Continue locally]
    Open -->|No| Local
    Fan -->|Yes| Future[Keep producer here and send a future]
    Future --> Queue
    Check -->|Yes| Queue[Relocate job into private queue]
    Queue --> Worker[Worker reduces in own arena]
    Queue --> Caller[Caller follows the other operand]
    Worker -->|Number or buffer| Join[Join operands]
    Caller --> Join
```

The diagram shows a handoff opportunity. Sampling, a pending input or a
full task queue can also leave the work local. The shared fallback is
available only before the first pool starts, not from a running private job.

The source nodes are freed on transfer. Each task owns its heap, free
list, waiting stack and collector. There are no cross-heap wires. A worker
can return a number or buffer without merging two heaps. Shared dynamic
buffers use atomic reference counts.

The compiler can sometimes expose parallelism before a function body is
entered. Consider `if a < 0 then b + 2 else b - 1`. The test demands `a`,
and **both** branches demand `b`. The compiler records this fact on the
linked definition, so a saturated call can evaluate independent arguments
concurrently. Replacing the last branch by `0` invalidates the inference:
evaluating `b` might now turn a terminating call into a divergent one.
The analysis propagates unary and binary demand summaries through direct calls.
It does not assume a constructor needs its fields or a lambda its captures.

When a worker needs a result that is not ready, it suspends its task. The
heap and demand path stay with that task, leaving the thread free to take
another job. Completion makes the waiting task runnable again, possibly
on a different thread. The caller, which handles effects, still waits for
its own results. The profile's `suspensions` count depends on timing.

Consider `f x - g x`, where `x` is a shared computation. Suppose `f` needs
`x` as a number, but `g` can do some work before it needs `x`. Must the
two calls run in sequence? The fan connecting them provides a place to
synchronize. The caller keeps the producer of `x` and the worker running
`g` gets a **future**, a promise of a scalar result. When the caller reaches
the fan, it computes `x` once and publishes the value. The worker waits
only if it asks for `x` before publication. It can even discard the input.

Unlike a general shared heap, this arrangement requires the caller to
prove that it needs the value. PINE follows strict builtins and calls with
a unary demand hint to find that proof. If both functions might ignore
`x`, forcing it could introduce divergence. The scheduler declines that
split. `PINE_PROFILE=1` reports successful fan handoffs as `futures`.

A balanced tree exposes two branches, but a common producer wired into both
can prevent a handoff. Conversely, a strict right fold may stream independent
mapped heads to workers while the caller follows the tail. This works for
both `head - fold tail` and `fold tail - head`. The scheduler starts by
sampling the left operand. If it quickly encounters the same operator and
pair of references again, it tries sampling the right operand instead.
Changing which operand is demanded first never exchanges the arguments of
the subtraction itself.

An ordinary join returns the worker budget assigned to that branch. A stream
returns its budget when its last outstanding result is collected. Later
phases of the same program can therefore use those workers again. Failed offers and
cheap samples temporarily suppress probing per operator, so a serial setup
phase need not prevent a later parallel phase. Use `PINE_WORKERS` (1 to 32,
including the caller) and `PINE_PROFILE` to test this distinction on the
[same image](performance.md).

## Garbage collection

Why collect garbage at all if the calculus already has erasers? Consider
the unselected branch of a switch. Its result wire now ends at an eraser,
but the caller has already continued down the selected branch. A demand-driven
reducer has no reason to visit every remaining pair in the discarded net.
Relying on erasure alone could leave that memory occupied indefinitely.

On a shared heap, a suspended job or a cell in a channel can be the only
owner of a live graph. A coordinated collection stops workers between
rewrites and includes those roots. Pipeline stages can instead collect
their own regions when ownership is exclusive. If local collection cannot
satisfy the next allocation, the coordinated collector remains available.
Few global pauses need not mean that little memory was reclaimed.

The collector uses **nonmoving mark-and-sweep** between rewrites:

1. Start from the root and the waiting stack. The root keeps the whole
    result alive even while readback descends into one of its fields.
2. Follow both auxiliary and principal connections, marking reachable nodes
    without expanding references or executing operators.
3. Return unmarked nodes to the worker's free list and drop their buffer
    references. Surviving nodes keep their addresses, so their wires need
    no adjustment.

The distinction is reachability, not demand. A suspended branch still
connected to a live switch survives collection. Once disconnected, it can
be reclaimed without evaluating it. A buffer shared with another worker
may outlive the nodes just swept.

The first collection normally starts at 16,384 allocated nodes. After a full
sweep, PINE normally waits for the allocated count to reach twice the number
of survivors plus 16,384, or one quarter of the heap's high-water mark in
nodes, whichever is larger. Near the arena limit it uses half the remaining
headroom instead. The high-water mark matters because a sweep visits even
the free slots. After a large temporary tree dies, small trees can reuse
that space without repeatedly scanning the entire heap. This rule does not
change the separate budgets for region-local collections. For large
pipelines, workers can sweep disjoint ranges after the caller marks the
shared roots.

Immutable cells live in a separate arena. The coordinator writes them
before publishing work; workers only read completed cells. The arena holds
up to 1,048,576 cells (48 MiB) and is released on the next image load.
Exhaustion falls back to graph copying. Because sharing reduces the number
of live graph nodes, PINE also sets a floor on shared collection triggers:
eight nodes per saved cell, capped at 1,048,576 nodes and a quarter of
`pine_cap`. This avoids repeated sweeps just because a large graph became
a small set of handles.

Reusing slots limits arena growth but need not return pages to the operating
system. Private heaps collect independently, so the heap limit applies per
worker. In shared mode `pine_cap` bounds the whole graph, not the separate
immutable arena.

## Reading a runtime profile

Run the same executable with different worker budgets. For example, for
a native build of the matrix benchmark:

```sh
PINE_WORKERS=1 PINE_PROFILE=1 ./matrix_mult 128 > /dev/null
PINE_WORKERS=4 PINE_PROFILE=1 ./matrix_mult 128 > /dev/null
```

The result goes to standard output and counters go to standard error.
Read `scheduler` first when present: `0` means no pool started, `1` means
private heaps and `2` means the shared heap. Other lines depend on the
build and the work actually encountered.

| Question | Counters to inspect |
| --- | --- |
| What crossed a private heap boundary? | `tasks`, `futures`, `subtrees`, `subtree_splits` |
| What happened at shared boundaries? | `claims`, `waits`, `deliveries`, `promotions`, `steals` |
| Did stages or native batches run? | `pipelines`, `transfers`, `native_calls`, `native_chunks` |
| How much data was shared? | `snapshots` at barriers, `conversions` before copying, `cells` stored |
| Why did a request not advance? | `unknown` for missing demand evidence, `vetoed` for failed route or producer checks |

`advances` counts admitted requests, not completed values. `deferred`
counts scans skipped because a watch still matched. Neither is a count of
saved interactions. Compare outputs first, then time runs with profiling
unset; see [Performance](performance.md).