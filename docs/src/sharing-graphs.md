# Sharing graphs

Consider `(fun x => x) 42`. On paper we substitute `42` for `x`. What
would we have to draw so that the same substitution could happen without
searching the body for occurrences of `x`?

The answer in `lib/lower.ml` is to do that search **once, during
translation**. After erasure and rank checking, `Lower.definition` walks
the remaining term. Each recursive call receives a *target*: the port
where the surrounding expression needs the result. Translating a term
means connecting it to that port. A variable occurrence just records the
target with its binder. There is no variable node to look up at runtime.

## Abstraction and application

Both `Lower.lambda` and `Lower.apply` allocate a single constructor node,
`CON`. It has one principal port (the solid dot) and two auxiliary ports
(left and right, in that order). The difference is **which port connects
to the surrounding expression**.

| Term | Principal | Auxiliary 1 | Auxiliary 2 |
| --- | --- | --- | --- |
| `fun x => body` | Target | Uses of `x` | Body |
| `f arg` | Function `f` | Argument `arg` | Target |

For the identity function, the body *is* the sole use of `x`. Translating
the body therefore joins the two auxiliary ports of the abstraction with
one wire. Applying the function places the application's principal port
against the abstraction's principal port:

![The identity abstraction loops its binder back to its body. Its principal port meets the application, whose auxiliary ports lead to 42 and the caller. Removing both constructors connects 42 directly to the caller.](sharing-identity.svg)

Read the left diagram from the bottom. The caller wants the result of the
application. Its argument is `42` and its function is the constructor above
it. When the two constructors meet, PINE joins corresponding auxiliary
ports: argument to binder, body to caller. Follow the loop and the result
is the wire on the right. This local rewrite implements beta reduction.
The same two connections work however large the body is.

## Where sharing enters

What if the body uses `x` twice, or never? Compare `fun x => 7` with
`fun x => x + x`. Here we draw the functions alone, before application.
The bottom wire is the value of the function, not the value of its body.

![In the constant function, the binder connects to an eraser and the body to 7. In the doubling function, a fan connects the binder to both inputs of addition, whose output connects to the body port.](sharing-binders.svg)

`Lower.lambda` collects the ports recorded for its parameter while it
translates the body. Then `Net.distribute` connects the binder to them:

- **No uses:** attach an eraser (`ERA`). Applying the constant function
  connects the argument to the eraser and the caller to `7`.
- **One use:** connect the binder directly to that port, as in the identity.
- **Two or more uses:** attach a fan (`DUP`). Its first auxiliary port
  serves the first use; its second distributes to the remaining uses by
  the same rule. Three uses need two fans, each with a fresh local label.

In the right diagram, imagine applying the function to `expensive 42`.
There is one graph for the argument. After the constructors disappear,
its root meets the fan, whose two outputs lead to the operands of `+`.
The compiler did not copy the argument expression into the body twice.
The fan labels distinguish duplication sites; they are not the ranks
inferred in the previous chapter.

Nested lambdas use the same construction. In `fun x => fun y => x`, the
inner body records a use with the **outer** binder. The inner binder gets
an eraser. The wire connecting the outer binder to the inner body is how
the graph represents the capture. A surviving `let x = value` with body
`body` is wired as `(fun x => body) value`.

## Operators and values

Look again at `OPR +` in the right diagram. `Lower.operator` connects the
left operand to the principal port, the right operand to the first
auxiliary port and the target to the second. The fan supplies both inputs;
the long wire on the right carries the sum back to the body port. Some
source operations reuse others: `a > b` becomes `b < a`, and `a != b`
compares the result of `a = b` with zero.

Literal values need no auxiliary ports. Integers and the encoded bits of
floats use `NUM`. So do `false` and `true` (zero and one), and `()` (zero).
The type checker has already established which operations may consume them.
A string literal instead becomes a `BUF` referring to its bytes. For
`"ab" ++ suffix`, the left operand is a single buffer, not a chain of
character constructors. The concatenation operator works on buffers.

An `if` uses a switch operator (`SWI`). The condition goes to its principal
port. A `CON` holds the branches in **zero, nonzero** order: `else` first,
`then` second. Both branches have graph representations, but choosing a
branch does not require computing both results.

There is an important distinction between two uses **in the same branch**
and one use **in each alternative**. Consider a step of insertion sort:

```optml
| Cons z zs =>
  if y <= z then Cons y (Cons z zs)
  else Cons z (insert y zs)
```

Both branches mention the tail `zs`, but only one will consume it. Wiring
the binder to a fan can make that fan commute through the remaining list as
the chosen branch demands it. The discarded side can stay connected to the
live graph, so tracing garbage collection alone cannot remove the extra work.

Instead, the compiler gives each alternative an input port for the tail and
applies the selected alternative to `zs` once. In a `match`, these extra
inputs come after the constructor fields. The tail is not forced by this
routing. The same rule applies to a list accumulator returned by one arm and
passed to a recursive call by another.

This is a wiring optimization during lowering. It considers algebraic data
bound immediately outside an `if` or multi-arm `match`, requires exactly one
use in every alternative and none in the condition or scrutinee. A value
needed twice within a branch still gets the ordinary sharing treatment.

## Data and definitions

An OptML data constructor is not simply a PINE `CON`. `Lower.construct`
builds a function accepting one handler per constructor, in declaration
order. For a list, `Nil` selects the first handler; `Cons x xs` selects the
second and applies it to `x` and `xs`. A `match` supplies those handlers
by applying the scrutinee to the translated branches. The same abstraction
and application wiring therefore implements case analysis.

Calls to other definitions, including recursive calls, use `REF` rather
than embedding another copy of the callee's body. This keeps the graph of
a recursive definition finite. [Graph templates and linking](linking.md)
explains how those references are resolved. For the rewrite rules, including
what happens when two fans meet, see
[PINE: reduction and parallelism](pine.md).