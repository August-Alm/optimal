# Working with ranks

Consider two ways of choosing a callback. Both have the same ordinary type.
The first abstracts over the callback, capturing the value to feed it:

```optml
def feed (flag: bool) (x: int) (left: int -> int) (right: int -> int): int =
  let apply = fun (f: int -> int) => f x
  if flag then apply left else apply right
```

OptML rejects this definition with `E0401`. The branches are mutually
exclusive, but `apply` has two syntactic uses. The compiler must find a
valid rank assignment for the shared binding before graph optimization.

Here the diagnostic points to the use of `x` in `f x`, labels the binding
`apply`, and shows the cycle:

```text
rank(apply) > rank(f) > rank(x) >= rank(apply)
```

The compiler reports one conflicting cycle. When some steps have no source
name, it can still explain the two conflicting requirements on a capture.

## Reading the constraints

Think of ranks as nonnegative integers attached to **occurrences of types**.
Two occurrences of `int` need not start with the same rank. You don't write
these integers in the source. The compiler must satisfy all of the following:

- An arrow ranks strictly above its domain and at least as high as its codomain.
- A data value ranks at least as high as each of its fields.
- An `if` or `match` result cannot outrank the condition or scrutinee.
- A local captured across a restricted expression must rank at least as high
  as that expression's threshold. An argument, constructor field or retained
  `let` initializer uses its expected type as threshold. Branches use the
  result type. A binder introduced inside the boundary doesn't cross it.

In `feed`, `apply` takes `f`, which takes `x`. The arrow rules therefore
require `rank(apply) > rank(f) > rank(x)`. But `x` comes from outside the
initializer for `apply`, so the capture requires `rank(x) >= rank(apply)`.
No choice of larger numbers will close this cycle. The fact that `x` is an
integer rather than a function doesn't help.

## Change what is shared

Choose the function first. The new initializer captures the two callbacks,
but `x` stays outside it:

```optml
def feed (flag: bool) (x: int) (left: int -> int) (right: int -> int): int =
  let f = if flag then left else right
  f x

def inc (x: int): int = x + 1
def twice (x: int): int = x * 2
def main: int = feed true 1 inc twice + feed false 20 inc twice
```

This returns `42`. The direct expression `if flag then left x else right x`
also works. It mentions `x` twice. **Duplication alone is not the error.**
The problematic constraint came from packaging `x` inside the shared helper.

When diagnosing a larger example, start with local functions, partial
applications and lambdas passed as arguments. Write down what each captures.
Try passing captured data explicitly, or returning a first-order result from
a branch instead of a closure. A single-use binding may disappear during
`let` elimination, so introducing a second use can change the outcome.
Moving the same expression behind a type annotation cannot remove a strict
cycle. Nor can `@total`: it checks termination for index computation, not ranks.