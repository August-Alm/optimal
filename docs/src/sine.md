# SINE: reduction and parallelism

## Labelled symmetric interaction combinators

Duplicators (`DUP`), also called **fans**, carry labels in the symmetric
interaction combinators at the heart of SINE, the Symmetric Interaction Net
Engine. When two fans meet, **equal labels annihilate; different labels
commute**. We write `DUPᵢ` for a fan with label `i`. Only equality matters:
the labels have no ordering and are not ranks.

A node, or *agent*, has exactly one **principal port**. Its other ports are
called **auxiliary ports**. A wire joins two ports. Wires have no direction
and never fork: to connect one computation to two uses, we need an agent.

| Agent | Symbol | Auxiliary ports | Role in a compiled net |
| --- | --- | --- | --- |
| Constructor `CON` | ζ | 2 | Connect an abstraction to an application, or build a pair. |
| Fan `DUPᵢ` | δᵢ | 2 | Share a binding between two uses. Copies of a fan retain its label. |
| Eraser `ERA` | ε | 0 | Discard an unused connection. |

Two agents joined at their principal ports form an **active pair**. Their
kinds and labels determine the rewrite. The rest of the net can be
arbitrarily large; the rule sees it only through the wires leaving the pair.
The six unordered pairs of agent kinds give seven cases because the
fan–fan interaction splits in two.

In the diagrams, a **solid dot** marks a principal port. Read each row from
left to right. The names `a1`, `a2`, `b1` and `b2` identify the same external
wires before and after the rewrite. Auxiliary port 1 is on the left in both
orientations.

### Annihilation: matching agents

![Two constructors or two fans both labelled i connect a1 to b1 and a2 to b2. Two erasers disappear.](sic-annihilation.svg)

Two constructors and two fans **with the same label** reconnect auxiliary
ports in the same order. This is the symmetry in SIC. Neither rule crosses
the wires. Two erasers have no auxiliary ports, so their annihilation leaves
nothing to reconnect.

For a concrete reading of the first row, let `a1` lead to the uses of a
lambda's parameter and `a2` to its body. Let `b1` lead to the supplied
argument and `b2` to the caller. The two new wires implement substitution
without walking the body. If the parameter occurs twice, a fan already
connects its uses to `a1`. What happens when that fan meets a constructor?

### Commutation: a constructor and a fan, or two unlike fans

![Top: CON and DUPᵢ commute. Bottom: DUPⱼ and DUPᵢ commute for i different from j. In both rows the lower agent is copied to a1 and a2 and the upper agent to b1 and b2.](sic-commutation.svg)

In the first row, each use, `b1` and `b2`, gets its own constructor. Each
original field, `a1` and `a2`, now meets a fan labelled `i`. Trace `a1`: its fan supplies the
**first** auxiliary port of both constructors. The fan at `a2` supplies
both **second** ports. The two inner wires cross without joining.

In the second row, `i ≠ j`. The wiring is identical, but the upper agent
is now `DUPⱼ`. Both copies at `b1` and `b2` retain `j`, while both copies
at `a1` and `a2` retain `i`. No fresh labels are introduced. If a copy
labelled `i` later meets another `DUPᵢ`, the annihilation rule applies.
Thus changing just one label can change the outcome from removing two
nodes to replacing them with four.

### Erasure: the two remaining pairs

![An ERA meeting either CON or DUPᵢ removes the binary agent and places one ERA on a1 and another on a2.](sic-erasure.svg)

Erasure is independent of the fan's label. In either row the binary agent
disappears and an eraser goes to each of its former auxiliary wires. This
is local erasure, not a traversal that frees everything behind those wires.
In particular, the rule does not have to decide whether some distant node
is still reachable from another part of the program.

## Extending labelled SIC to SINE

In the diagrams, `i` stands for the fan's **full identity**. SINE checks
both the static label and the runtime identity assigned on expansion.
Two expansions of the same definition can therefore produce fans with the
same static label that must commute. By contrast, copies made by commutation
preserve both parts of the identity. SINE also labels constructors: matching
constructors annihilate and differently labelled constructors commute.
The [rank analysis](rank-analysis.md) constrains which nets the compiler
produces; the reducer doesn't solve rank constraints at runtime.

The remaining extensions let a small net describe a recursive program and
operate directly on machine values:

| Agent | What happens during reduction |
| --- | --- |
| `REF` | A demanded reference expands to a fresh instance of a definition, with fresh fan identities. This also applies when it meets a fan. |
| `NUM` | Carries 60 bits. The operator interprets them as an integer or a float. `FLOAT_RESULT` marks a final float for display. |
| `BUF` | Holds immutable bytes. A fan can share the buffer by retaining a reference. |
| `OPR` | A binary agent with an operand at its principal port, another at auxiliary port 1 and the result at port 2. |
| `TOK` | The unique world token orders [foreign calls](ffi.md) through `PUSH` and `CALL`. |

An ordinary arithmetic operator needs both operands. If only one is ready,
the reducer saves it and turns the principal port towards the other operand,
remembering their order for operations such as subtraction. `SWI` is different:
it demands only the selector. Zero selects the first branch of a constructor
pair; a nonzero value selects the second. The other branch receives an eraser.

The interaction rules tell us **how** to rewrite a pair, not **which** pair to
rewrite next. SINE follows connections from a requested result slot, saving
waiting nodes on a stack. After a rewrite it resumes at the nearest waiting
node. Active pairs outside this demand path need never run. The distinction
between an arithmetic operator and a switch therefore matters to the scheduler.

## Parallelism requires an ownership boundary

For a demanded strict operator, both operands are needed. While following
one, the caller may offer the other to an idle worker. The candidate must
contain a reference, fit within the 128-node search bound and have only one
connection back to the caller. References that can reach token operations
are excluded transitively. A conditional does not license evaluation of
both alternatives.

```mermaid
flowchart TD
    Demand[Demanded strict operator] --> Check{Independent component?}
    Check -->|No| Local[Continue locally]
    Check -->|Yes| Queue[Relocate into queue]
    Queue --> Worker[Worker reduces in own arena]
    Queue --> Caller[Caller follows first operand]
    Worker -->|Number or buffer| Join[Join operands]
    Caller --> Join
```

The source nodes are freed on transfer. Each worker owns its heap, free
list, waiting stack and collector. There are no cross-heap wires. A worker
can return a number or buffer without merging two heaps. Shared dynamic
buffers use atomic reference counts.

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
phase need not prevent a later parallel phase. Use `SINE_WORKERS` (1 to 32,
including the caller) and `SINE_PROFILE` to test this distinction on the
[same image](performance.md).

## Garbage collection

Why collect garbage at all if the calculus already has erasers? Consider
the unselected branch of a switch. Its result wire now ends at an eraser,
but the caller has already continued down the selected branch. A demand-driven
reducer has no reason to visit every remaining pair in the discarded net.
Relying on erasure alone could leave that memory occupied indefinitely.

### Representing a wire

A port occupies a 64-bit word. Four bits hold the tag. A binary port uses
the remaining bits for a 48-bit node index and a 12-bit extension. Each
binary node occupies two adjacent slots, one per auxiliary port. Two
auxiliary slots wired together contain reciprocal `VAR` references. A side
table records principal connections so traversal can proceed from an
auxiliary port back through its agent. Slot zero holds the root.

### Reclaiming a disconnected net

Each worker runs a **nonmoving mark-and-sweep collector** between rewrites:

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

The first collection normally starts at 16,384 allocated nodes. Subsequent
thresholds depend on how many nodes survived and the space left in the arena.
Reusing slots limits arena growth but need not return pages to the operating
system. Since no wires cross worker heaps, one worker can collect without
stopping the others. The corresponding cost is that the arena limit applies
**per worker**, not to the run as a whole.