# Polarized labelled interaction combinators

PINE (Polarized Interaction Net Engine) connects a positive port to a
negative port. Signs describe interfaces, not evaluation order. In particular
a binder supplies a variable but is not an independent result to evaluate.

| Agent | Principal | First | Second |
|---|---|---|---|
| LAM | + | + | - |
| APP | - | - | + |
| DUP (fan) | - | + | + |
| SUP (fan) | + | - | - |
| PAIR | + | - | - |
| SELECT | - | + | + |
| Strict operator | - | - | + |

Numbers, buffers, tokens and references produce values. A discarded output
meets a negative eraser; an unused negative input can instead meet a positive
empty port. The two empty endpoints have the same erasure behavior.
PAIR and SELECT are the data and elimination orientations of the structural
pair used by switches. They are not labelled fans. A switch consumes a test
and a pair of alternatives; it connects SELECT to that pair, routes the
chosen field to the result and discards the other field.

## Structural rules

An active pair has opposite principal signs. LAM meets APP by connecting
corresponding auxiliaries (beta reduction). PAIR meets SELECT the same way.
DUP and SUP annihilate this way **only for equal dynamic identities**.
Corresponding auxiliaries have opposite signs in all three cases.

Different fan identities commute, as do a fan and a structural constructor.
For each auxiliary of the first agent put a copy of the second agent on its
old wire, and conversely. Give each copy's principal the sign of the
auxiliary it replaces, preserving its family and fan identity. Connect the
copies in a square: auxiliary `j` of copy `i` on one side meets auxiliary
`i` of copy `j` on the other. In particular DUP meeting LAM creates two
lambdas, a SUP on the binder and a DUP on the body. A scalar meeting DUP
supplies both outputs; a buffer acquires a second reference.

## Preservation

Represent signs by 1 and -1. For an agent family A let `a[i]` be the
sign of auxiliary `i` relative to its principal. The factors are `(1,-1)`
for lambda/application and `(-1,-1)` for fans and pairs. Suppose the two
principals have signs `s` and `-s`. The new internal edge at `(i,j)` has
endpoint signs `s*a[i]*b[j]` and `-s*b[j]*a[i]`, which are opposite.
External signs are unchanged by construction. Erasing signs identifies
LAM and APP, PAIR and SELECT with the old constructor, and DUP and SUP
with the old labelled fan. The same wires are reconnected in either
description, so each structural step projects to its unpolarized step.
This argument concerns well-formed structural redexes, not arbitrary
untyped images, task synchronization or memory reclamation.