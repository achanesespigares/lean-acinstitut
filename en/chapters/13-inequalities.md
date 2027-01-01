---
title: Inequalities
subtitle: Adding, multiplying, squaring… and letting Lean look for the combination
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Equalities are easy: you can do the same thing to both sides without thinking. Inequalities aren't. You can **add** them: if *a* ≤ *b* and *c* ≤ *d*, then *a* + *c* ≤ *b* + *d*. But when you **multiply** you have to look at the sign: a positive number keeps the direction, and a negative one reverses it (from 2 < 3 you get −6 > −9). And when you square, it depends: −3 < 2, but 9 > 4.

Half the mistakes people make with inequalities in high school come from forgetting one of these rules. Lean doesn't forget them. And it has tactics that look on their own for the combination of hypotheses that leads to the conclusion.

## The question

How do you prove inequalities in Lean? What does `linarith` do internally, and when isn't it enough? How do you prove an inequality with squares, such as 2*xy* ≤ *x*² + *y*²?

## The idea

Lean has a tactic for each type of inequality:

| Tactic | What it's for | Example |
|---|---|---|
| `linarith` | Linear combinations of hypotheses: adding, subtracting, multiplying by positive numbers | from *x* + *y* ≤ 5 and *x* − *y* ≤ 1, you get *x* ≤ 3 |
| `nlinarith` | The same, also multiplying hypotheses by each other and using squares | 2*xy* ≤ *x*² + *y*², with a hint |
| `positivity` | Showing that something is positive or nonnegative, from its form | 0 < *x*² + 1 |
| `gcongr` | Comparing two expressions of the same form piece by piece | *a* ≤ *b* ⇒ *a*² + 3*a* ≤ *b*² + 3*b* |

:::{important} How linarith works
`linarith` assumes the **opposite** of the goal and looks for a contradiction: a sum of hypotheses, each multiplied by a positive number, that gives 0 < 0. If it finds one, the goal is proved by contradiction (Chapter 8). If there is no such **linear** combination, it fails, even if the goal is true.
:::

## Building it

### 1 · The rules of order

:::{tip} Predict
If *a* ≤ *b* and *c* ≤ 0, what is the relation between *a* · *c* and *b* · *c*?
:::

```lean
import Mathlib

example (a b c d : ℝ) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  linarith

example (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  exact mul_le_mul_of_nonneg_right h hc

example (a b c : ℝ) (h : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  nlinarith
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Adding is fine, multiplying needs care","etiqueta":"linarith · mul_le_mul · nlinarith","idea":"You can add inequalities with no conditions. To multiply you need the sign: a number ≥ 0 keeps the direction, a number ≤ 0 reverses it.","notas":{"1":"Adding two inequalities: `linarith` does it with no hints.","2":"Multiplying by *c* ≥ 0 keeps the direction. The theorem carries the condition in its name: *nonneg*, “nonnegative”.","3":"With *c* ≤ 0, the direction is reversed: *b* · *c* ≤ *a* · *c*. `nlinarith` multiplies `h` by `hc` and finds it."}},"archivo":"datos/trazas/13-inequalities-1.json"}
```

- Adding inequalities has no conditions, and `linarith` does it on its own.
- Multiplying does: `mul_le_mul_of_nonneg_right` says that if *a* ≤ *b* and 0 ≤ *c*, then *a* · *c* ≤ *b* · *c*. Without the hypothesis `hc`, you can't use the theorem, and the inequality could be false.
- With *c* ≤ 0 the direction is reversed. `nlinarith` finds it by multiplying the hypotheses: (*b* − *a*) ≥ 0 times (−*c*) ≥ 0 gives a product ≥ 0, which is precisely *a* · *c* − *b* · *c* ≥ 0, the reversed inequality.

### 2 · What `linarith` does, and where it falls short

```lean
import Mathlib

example (x y : ℝ) (h1 : x + y ≤ 5) (h2 : x - y ≤ 1) : x ≤ 3 := by
  linarith

example (x : ℝ) : x ≤ x ^ 2 + 1 := by
  linarith
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Linear combinations","etiqueta":"linarith · error","espera_error":true,"idea":"`linarith` finds that adding `h1` and `h2` gives 2*x* ≤ 6. In the second example no linear combination is possible: *x*² is a product, and for `linarith` it's just another number, unrelated to *x*.","notas":{"1":"Adding `h1` and `h2`: 2*x* ≤ 6, that is, *x* ≤ 3.","2":"It fails: the panel in the error shows the negated goal, `x ^ 2 + 1 < x`, and that it found no contradiction."}},"archivo":"datos/trazas/13-inequalities-2.json"}
```

- In the first example, `linarith` adds the two hypotheses: (*x* + *y*) + (*x* − *y*) ≤ 5 + 1, that is, 2*x* ≤ 6. It's what we'd do by hand, but without having to see what to add.
- In the second, the goal is true for every *x* (*x*² − *x* + 1 = (*x* − ½)² + ¾ > 0), but `linarith` fails. The message shows what it tried: with the negated goal, `x ^ 2 + 1 < x`, it found no contradiction.
- The reason: for `linarith`, `x ^ 2` is just another unknown number, as if it were called *z*. And from *z* + 1 < *x*, with no more information, nothing absurd follows. You need a tactic that knows squares aren't negative.

### 3 · Squares: the hint `nlinarith` needs

The key inequality: 2*xy* ≤ *x*² + *y*², for any *x* and *y*. On the board you prove it in one line: (*x* − *y*)² ≥ 0 and, expanding, *x*² − 2*xy* + *y*² ≥ 0.

```lean
import Mathlib

example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

example (x : ℝ) : x ≤ x ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - 1)]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The square that explains it all","etiqueta":"nlinarith · sq_nonneg","idea":"`sq_nonneg (x - y)` is the fact 0 ≤ (*x* − *y*)². With it, the inequality is linear: you only have to expand the square. The hint is the idea of the proof.","notas":{"1":"0 ≤ (*x* − *y*)² = *x*² − 2*xy* + *y*²: exactly what we're asked for.","2":"0 ≤ (*x* − 1)² = *x*² − 2*x* + 1, so *x*² + 1 ≥ 2*x*… and `nlinarith` combines whatever it needs to get to *x*."}},"archivo":"datos/trazas/13-inequalities-3.json"}
```

- The **hints** go inside the brackets: facts that `nlinarith` adds to the hypotheses. `sq_nonneg (x - y)` is the theorem “a square is never negative” applied to *x* − *y*: `0 ≤ (x - y) ^ 2`.
- With that hint, `nlinarith` expands the square and the inequality becomes linear in *x*², *xy* and *y*². From there it works like `linarith`.
- Without the hint, `nlinarith` fails on 2*xy* ≤ *x*² + *y*²: it tries products of hypotheses, but (*x* − *y*)² doesn't occur to it. Choosing the square is the creative part of the proof, and it's still up to you.
- 2*xy* ≤ *x*² + *y*² is the inequality between the arithmetic and geometric means in disguise: with *x* = √*a* and *y* = √*b*, it says that √(*ab*) ≤ (*a* + *b*)/2.

### 4 · Monotonicity and positivity

Two tactics for two very common situations: comparing expressions of the same form, and seeing that something is positive.

```lean
import Mathlib

example (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 + 3 * a ≤ b ^ 2 + 3 * b := by
  gcongr

example (x : ℝ) : 0 < x ^ 2 + 1 := by
  positivity
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Piece by piece","etiqueta":"gcongr · positivity","idea":"`gcongr` sees that both sides have the same form and compares them piece by piece: *a*² with *b*² and 3*a* with 3*b*. `positivity` looks at how an expression is built to find its sign.","notas":{"1":"Both pieces follow from *a* ≤ *b*. For *a*² ≤ *b*² you also need 0 ≤ *a*: `gcongr` finds it in `ha`.","2":"A square is ≥ 0 and 1 is > 0: the sum is > 0."}},"archivo":"datos/trazas/13-inequalities-4.json"}
```

- `gcongr` (short for *generalized congruence*) compares two expressions with the same structure. Here it reduces the goal to *a*² ≤ *b*² and 3*a* ≤ 3*b*, and both follow from `h`.
- To square, you need *a* ≥ 0: with *a* = −3 and *b* = 2, *a*² ≤ *b*² is false. `gcongr` looks for that condition among the hypotheses, and if it doesn't find it, it leaves it as a goal.
- `positivity` decides the sign of an expression by looking at its pieces: squares are ≥ 0, positive constants are > 0, the sum of something ≥ 0 and something > 0 is > 0, the product of positives is positive…
- Neither `gcongr` nor `positivity` does algebra: they reason with the **form** of the expression. That's why they're fast and predictable.

::::{div}
:class: afondo
### 5 · Bernoulli's inequality

A classic inequality that brings together induction and `nlinarith`: if *x* ≥ −1, then (1 + *x*)*ⁿ* ≥ 1 + *nx* for every natural number *n*. You can use it, for example, to see that (1 + 1/*n*)*ⁿ* ≥ 2.

```lean
import Mathlib

theorem bernoulli_ineq (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n
  case zero => simp
  case succ k ih =>
    push_cast
    rw [pow_succ]
    nlinarith [sq_nonneg x]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"(1 + x)ⁿ ≥ 1 + nx","etiqueta":"in depth · induction · nlinarith · ↑","idea":"In the step, (1 + *x*)ᵏ⁺¹ = (1 + *x*)ᵏ · (1 + *x*) ≥ (1 + *kx*)(1 + *x*) = 1 + (*k* + 1)*x* + *kx*² ≥ 1 + (*k* + 1)*x*. You need 1 + *x* ≥ 0 to multiply the hypothesis, and *kx*² ≥ 0 at the end.","notas":{"1":"Notice the arrow ↑: *n* is natural and *x* is real, and to multiply them Lean converts *n* to a real number.","2":"Base: 1 + 0 · *x* = 1 = (1 + *x*)⁰.","3":"Compare before and after: the arrow no longer wraps *k* + 1, and now ↑*k* · *x* appears in the goal, the same as in `ih`.","4":"(1 + *x*)ᵏ⁺¹ = (1 + *x*)ᵏ · (1 + *x*).","5":"`nlinarith` multiplies `ih` by 1 + *x* ≥ 0 (which follows from `hx`) and uses *x*² ≥ 0 for the leftover term."}},"archivo":"datos/trazas/13-inequalities-5.json"}
```

Something new appears in the statement: `1 + n * x` multiplies a natural number by a real one. Lean doesn't mix types without telling you: it converts *n* to a real number, and marks it with an arrow, `↑n`. This is called a **coercion** (or *cast*). In the step, `↑(k + 1)` is the conversion of *k* + 1, and `push_cast` distributes it: ↑*k* + 1. Without that step, `nlinarith` wouldn't see the connection with `ih`.

The reasoning in the step, by hand:

(1 + *x*)*ᵏ*⁺¹ = (1 + *x*)*ᵏ* (1 + *x*) ≥ (1 + *kx*)(1 + *x*) = 1 + (*k* + 1)*x* + *kx*² ≥ 1 + (*k* + 1)*x*.

The first inequality multiplies `ih` by 1 + *x*, which is ≥ 0 thanks to `hx`: this is where the hypothesis *x* ≥ −1 is used. The second drops the term *kx*² ≥ 0. `nlinarith` finds both steps: it tries the product of `ih` and `hx` on its own, and the hint `sq_nonneg x` gives it *x*² ≥ 0.

The hypothesis *x* ≥ −1 isn't there for decoration: with *x* = −4 and *n* = 3, 1 + 3 · (−4) = −11, but (1 − 4)³ = −27, and −11 ≤ −27 is false.
::::

:::{admonition} The same idea in three languages
:class: seealso
2*xy* ≤ *x*² + *y*² for real *x*, *y* (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: nlinarith with the hint (x - y)² ≥ 0
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]
```

```coq
(* Rocq (Coq): nra, with the same hint as a hypothesis *)
Require Import Reals Lra Psatz.
Open Scope R_scope.
Lemma mean : forall x y : R, 2 * x * y <= x ^ 2 + y ^ 2.
Proof.
  intros x y.
  assert (h : 0 <= (x - y) ^ 2) by apply pow2_ge_0.
  nra.
Qed.
```

```isabelle
(* Isabelle: the square, and simp expands it *)
lemma mean: "2 * x * y <= x^2 + (y::real)^2"
proof -
  have "0 <= (x - y)^2" by simp
  then show ?thesis by (simp add: power2_diff)
qed
```

All three need the same idea: that (*x* − *y*)² ≥ 0. In Rocq, `nra` (*nonlinear real arithmetic*, Rocq's `nlinarith`) fails without it with *No applicable tactic*, just like `nlinarith` without the hint. In Isabelle you write it the way you would on the board: you state 0 ≤ (*x* − *y*)², and `simp` with the formula for the square of a difference (`power2_diff`) does the rest. The machine does the mechanical part; in all three, the idea of the square is up to you.
:::

## Connections

- `linarith` is an automatic proof by contradiction: it negates the goal and looks for the contradiction, like `by_contra` in Chapter 8.
- `calc` from Chapter 10 chains inequalities by hand; `linarith` and `nlinarith` look for the chain on their own when it's a combination of the hypotheses.
- The induction of Chapter 11 works just as well for inequalities, as in Bernoulli's or in *n* + 1 ≤ 2*ⁿ*.
- The inequalities with ε in Chapter 18 (sequences and limits) are proved with these same tactics. And Chapter 23 opens up other automatic tactics: `simp`, `omega` and `decide`.

## What is still missing

`nlinarith` had to expand (*x* − *y*)² to see that it was *x*² − 2*xy* + *y*². Behind that calculation is `ring`, which has shown up again and again, closing algebraic equalities. What exactly does `ring` know? Why does it work with the integers and the reals but not with the subtraction of natural numbers? And what do you do when it isn't enough? We'll see it in **Algebra with `ring`**.

## Exercises

1. **Solving for x.** With `h : 2 * x + 1 ≤ 7` and `x : ℝ`, prove `x ≤ 3`.

2. **Strict and non-strict.** With `a ≤ b` and `c < d`, prove `a + c < b + d`. What kind of inequality do you get when you add a ≤ and a <?

3. **Always positive.** Prove `0 ≤ a ^ 2 + b ^ 2` and, with `n : ℕ`, `(0 : ℝ) < 2 ^ n`. Which tactic do you use?

4. **The square of the sum.** Prove `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` for real *x*, *y*. What hint do you give `nlinarith`?

5. **Piece by piece.** With `h : a ≤ b` and `hc : 0 ≤ c`, prove `a * c + 1 ≤ b * c + 1` with a single tactic.

6. **Without a hint.** What happens if you write `nlinarith` without brackets to prove `2 * x * y ≤ x ^ 2 + y ^ 2`? What about `linarith`?

::::{div}
:class: afondo
7. **The counterexample.** Check in Lean that, with *x* = −4 and *n* = 3, Bernoulli's inequality is false: prove `¬ ((1 : ℝ) + 3 * (-4) ≤ (1 + -4) ^ 3)`. Which step of the proof fails when *x* < −1?

8. **The triangle inequality.** Search Mathlib for the theorem that says |*a* + *b*| ≤ |*a*| + |*b*|. Hint: it's called `abs_add_le`. Use it to prove the inequality for real *a*, *b* in a single expression.
::::

## Answers

1. `linarith`: from 2*x* + 1 ≤ 7 you get 2*x* ≤ 6.
2. `linarith`. Adding a ≤ and a < gives a <: one “strict” is enough to make the sum strict.
3. `positivity` in both cases. A sum of squares is ≥ 0, and a power of a positive number is positive.
4. ```lean
   example (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
     nlinarith [sq_nonneg (x - y)]
   ```
   The same hint as in section 3: 2(*x*² + *y*²) − (*x* + *y*)² = (*x* − *y*)².
5. `gcongr`. It compares the two pieces that change, *a* · *c* with *b* · *c*, and uses `hc` to be able to multiply.
6. Both fail with *linarith failed to find a contradiction*. Without the hint, `nlinarith` doesn't find the square (*x* − *y*)², and for `linarith` the products are unknown numbers with no relation to each other.

::::{div}
:class: afondo
7. `example : ¬ ((1 : ℝ) + 3 * (-4) ≤ (1 + -4) ^ 3) := by norm_num`. When *x* < −1, 1 + *x* is negative, and multiplying `ih` by 1 + *x* reverses the inequality: the first step of the reasoning no longer holds.
8. `example (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b`. You can read the name: the absolute value (`abs`) of a sum (`add`) is less than or equal (`le`) to…
::::
