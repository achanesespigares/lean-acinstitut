---
title: Proving that the exercise maker works
subtitle: A guided project. What the SageMath book checked in twelve cases, proved for all of them
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## The project

The last chapter of the SageMath book built an **exercise maker**: it chose the solution at random and worked backward to the question. For a quadratic equation with roots *r*₁ and *r*₂, it wrote *a*(*x* − *r*₁)(*x* − *r*₂) = 0. For a system with solution (2, −1, 3), it looked for a matrix with determinant ±1 and calculated the right-hand sides.

Sage checked everything: twelve equations solved out of twelve, seven doctests out of seven. But that chapter ended with something still missing:

> Checking many cases isn't **proving** that something holds for all of them.

In this project we supply what was missing. At the end we'll have, proved in Lean for **any** choice the maker makes:

- that the equation it makes has exactly the chosen roots, and no others;
- that its discriminant is always a perfect square;
- that the maker's filters do what they say;
- that a system with determinant ±1 has a unique integer solution, and that the inverse has integer entries;
- and, in the In depth section, the formula for the area between the parabola and the axis.

Everything you need is already in the book: `ring` (Chapter 14), “or” and cases (Chapter 7), inequalities (Chapter 13), derivatives (Chapter 19) and `decide` (Chapter 23).

## The idea

- In Sage, each exercise was a **case**: some specific numbers that were checked. In Lean, each claim is a **theorem** with variables: any *a*, *r*₁ and *r*₂.
- A theorem with variables holds for all the exercises at once, the ones the maker has already made and the ones it will make with any seed.
- Each step of the project has an **Aim** (which of the maker's claims we prove) and a **Check** (how you can see that what we've proved agrees with what Sage calculated).

## Step 1 · The equation has the chosen roots

**Aim:** prove that *a*(*x* − *r*₁)(*x* − *r*₂) is the expression *a*·*x*² + *b*·*x* + *c* with *b* = −*a*(*r*₁ + *r*₂) and *c* = *a*·*r*₁·*r*₂, and that *r*₁ and *r*₂ make it zero.

:::{tip} Predict
To check that *r*₁ is a root you have to replace *x* with *r*₁. Which factor becomes zero?
:::

```lean
import Mathlib

theorem expand (a r₁ r₂ x : ℤ) :
    a * (x - r₁) * (x - r₂) = a * x ^ 2 - a * (r₁ + r₂) * x + a * (r₁ * r₂) := by
  ring

theorem root_one (a r₁ r₂ : ℤ) : a * (r₁ - r₁) * (r₁ - r₂) = 0 := by
  simp

theorem root_two (a r₁ r₂ : ℤ) : a * (r₂ - r₁) * (r₂ - r₂) = 0 := by
  simp
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The equation, from its roots","etiqueta":"project · ring · simp","idea":"The maker writes *b* = −*a*(*r*₁ + *r*₂) and *c* = *a*·*r*₁·*r*₂. `ring` proves that this is the same as expanding *a*(*x* − *r*₁)(*x* − *r*₂), for any *a*, *r*₁, *r*₂ and *x*. And when you replace *x* with a root, one factor is zero.","notas":{"1":"Expand and compare: `ring`, for all the values at once.","2":"With *x* = *r*₁, the factor *r*₁ − *r*₁ is 0, and `simp` sees it: the whole product is 0.","3":"The same with *r*₂: the last factor is *r*₂ − *r*₂ = 0."}},"archivo":"datos/trazas/26-exercise-maker-1.json"}
```

- `expand` is the formula used by the function `equation(a, r1, r2)` in the Sage book, proved once and for all for every integer. It's the same identity you see in class when you “undo” the factorization.
- `root_one` and `root_two` say that the chosen roots **are** roots. `simp` sees it because it knows *r* − *r* = 0 and *a* · 0 = 0.
- Everything is in ℤ, as in the maker: *a*, *r*₁ and *r*₂ were integers.

**Check:** the first equation in Sage, with the seed 2026, was (1, −1, −2), with roots 2 and −1. With `expand 1 2 (-1) x`, *b* = −1 · (2 + (−1)) = −1 and *c* = 1 · (2 · (−1)) = −2.

## Step 2 · The discriminant is a square

**Aim:** prove that *b*² − 4*ac* = (*a*(*r*₁ − *r*₂))², and therefore that the discriminant is always a perfect square.

```lean
import Mathlib

theorem discriminant (a r₁ r₂ : ℤ) :
    (-(a * (r₁ + r₂))) ^ 2 - 4 * a * (a * (r₁ * r₂)) = (a * (r₁ - r₂)) ^ 2 := by
  ring

theorem disc_square (a r₁ r₂ : ℤ) :
    IsSquare ((-(a * (r₁ + r₂))) ^ 2 - 4 * a * (a * (r₁ * r₂))) := by
  rw [discriminant]
  exact ⟨a * (r₁ - r₂), by ring⟩

example : (3 : ℤ) ^ 2 - 4 * 3 * (-60) = 27 ^ 2 := by
  norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Always a square","etiqueta":"project · discriminant · IsSquare","idea":"In Sage, the discriminants were 9, 729, 0 and 324, and one line of reasoning said they would always be squares. Here that reasoning is a theorem: *b*² − 4*ac* = (*a*(*r*₁ − *r*₂))², for any choice.","notas":{"1":"The discriminant identity, expanding both sides.","2":"The discriminant is replaced with (*a*(*r*₁ − *r*₂))², using the previous theorem.","3":"Being a square means “there exists *r* with *x* = *r* · *r*”: the witness is *a*(*r*₁ − *r*₂)…","4":"…and `ring` checks that its square is *r* · *r*.","5":"The case from Sage (3, 3, −60): 9 + 720 = 729 = 27²."}},"archivo":"datos/trazas/26-exercise-maker-2.json"}
```

- `IsSquare x` is Mathlib's definition of “*x* is a perfect square”: there exists an *r* with *x* = *r* · *r*. You prove it like any “there exists”: by giving the witness (Chapter 9).
- `rw [discriminant]` reuses the previous theorem. That's how you build a project: each step rests on the ones already proved.
- The fact that the discriminant is a square is **why** the quadratic formula leaves no square root in the answer: √(*b*² − 4*ac*) = |*a*(*r*₁ − *r*₂)| is an integer.

**Check:** the second equation in Sage was (3, 3, −60), with roots 4 and −5 and discriminant 729. The theorem says that it's (3 · (4 − (−5)))² = 27² = 729, and `norm_num` confirms it with the numbers.

## Step 3 · There are no other roots

**Aim:** prove that, if *a* ≠ 0, the only solutions of *a*(*x* − *r*₁)(*x* − *r*₂) = 0 are *r*₁ and *r*₂.

```lean
import Mathlib

theorem only_those (a r₁ r₂ x : ℤ) (ha : a ≠ 0) :
    a * (x - r₁) * (x - r₂) = 0 ↔ x = r₁ ∨ x = r₂ := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact absurd h3 ha
      · left
        linarith
    · right
      linarith
  · rintro (h | h) <;> subst h <;> ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Exactly those two","etiqueta":"project · ↔ · mul_eq_zero · cases","idea":"A product is zero if and only if some factor is (`mul_eq_zero`). Since *a* ≠ 0, it has to be *x* − *r*₁ = 0 or *x* − *r*₂ = 0. And the other way around, if *x* is *r*₁ or *r*₂, the product is zero.","notas":{"1":"An “if and only if”: two directions.","2":"First: we assume that the product is 0.","3":"`a * (x - r₁) * (x - r₂)` is (*a*(*x* − *r*₁)) · (*x* − *r*₂): either the first piece is 0, or the second is.","4":"If the first piece is 0: either *a* = 0, or *x* − *r*₁ = 0.","5":"*a* = 0 clashes with `ha : a ≠ 0`: impossible case.","6":"If *x* − *r*₁ = 0, we choose the left side of the “or”…","7":"…and *x* = *r*₁ comes from `h4`.","8":"If *x* − *r*₂ = 0, the right side…","9":"…and *x* = *r*₂.","10":"The other way around: in both cases *x* is replaced and the product is zero, with a single line for the two."}},"archivo":"datos/trazas/26-exercise-maker-3.json"}
```

- `mul_eq_zero` says that *x* · *y* = 0 ↔ *x* = 0 ∨ *y* = 0. It's the property you use in class to solve factored equations, and in ℤ (and in ℝ) it's a theorem of Mathlib.
- The hypothesis *a* ≠ 0 is essential: if *a* = 0, every *x* is a solution. The maker chose *a* from 1, 2 and 3, so it always satisfies it.
- The other direction uses Chapter 25: `rintro (h | h) <;> subst h <;> ring` deals with both cases in the same line.

**Check:** this theorem is what the In depth section of the Sage chapter checked with `solve` in twelve equations. Here it holds for **all** the ones the maker could ever make.

## Step 4 · The filters do what they say

**Aim:** the maker threw out repeated roots, roots equal to 0 and opposite roots. Prove that, with those filters, the exercise has two different roots, *c* ≠ 0 and *b* ≠ 0.

```lean
import Mathlib

theorem filter_c (a r₁ r₂ : ℤ) (ha : a ≠ 0) (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) :
    a * (r₁ * r₂) ≠ 0 := by
  exact mul_ne_zero ha (mul_ne_zero h1 h2)

theorem filter_b (a r₁ r₂ : ℤ) (ha : a ≠ 0) (h : r₁ + r₂ ≠ 0) :
    -(a * (r₁ + r₂)) ≠ 0 := by
  exact neg_ne_zero.mpr (mul_ne_zero ha h)

theorem disc_pos (a r₁ r₂ : ℤ) (ha : a ≠ 0) (h : r₁ ≠ r₂) :
    0 < (a * (r₁ - r₂)) ^ 2 := by
  have h' : a * (r₁ - r₂) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr h)
  positivity
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Filters with a guarantee","etiqueta":"project · mul_ne_zero · positivity","idea":"If no factor is zero, the product isn't zero (`mul_ne_zero`). With that, each of the maker's filters becomes a guarantee: *c* ≠ 0, *b* ≠ 0, and a positive discriminant (two different roots).","notas":{"1":"*c* = *a*·*r*₁·*r*₂, with all three factors different from 0.","2":"*b* = −*a*(*r*₁ + *r*₂): if *a* ≠ 0 and *r*₁ + *r*₂ ≠ 0, the product isn't 0, and neither is its opposite.","3":"*a*(*r*₁ − *r*₂) isn't 0, because *r*₁ ≠ *r*₂ means *r*₁ − *r*₂ ≠ 0.","4":"And the square of something that isn't zero is positive: `positivity` uses `h'`."}},"archivo":"datos/trazas/26-exercise-maker-4.json"}
```

- `mul_ne_zero ha h` says: if *a* ≠ 0 and *b* ≠ 0, then *a* · *b* ≠ 0. In ℤ it's true because there are no zero divisors.
- `disc_pos` puts step 2 together with the filter for different roots: the discriminant is (*a*(*r*₁ − *r*₂))², and it's **strictly** positive. Two different roots, as it should be.
- `positivity` (Chapter 13) knows that a square is positive if the base isn't zero, and it looks for that hypothesis among the ones there are.

**Check:** the third and fourth equations in Sage, (1, −6, 9) and (3, −18, 0), were bad ones: a double root 3 (discriminant 0) and a root 0 (*c* = 0). They're exactly the cases that the hypotheses `h : r₁ ≠ r₂` and `h1 : r₁ ≠ 0` leave out.

## Step 5 · The specific system

**Aim:** check in Lean the system that Sage made: *A* = [[1, −2, 3], [2, −3, 2], [−1, 2, −2]], with solution (2, −1, 3) and *b* = (13, 13, −10), and its integer inverse.

```lean
import Mathlib

open Matrix

def A : Matrix (Fin 3) (Fin 3) ℤ := !![1, -2, 3; 2, -3, 2; -1, 2, -2]
def B : Matrix (Fin 3) (Fin 3) ℤ := !![2, 2, 5; 2, 1, 4; 1, 0, 1]

example : A.det = 1 := by
  simp [A, Matrix.det_fin_three]

example : A * B = 1 := by
  decide

example : B * A = 1 := by
  decide

example : A *ᵥ ![2, -1, 3] = ![13, 13, -10] := by
  decide

example : B *ᵥ ![13, 13, -10] = ![2, -1, 3] := by
  decide
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The Sage matrix, in Lean","etiqueta":"project · Matrix · det · decide","idea":"*A* has determinant 1, and its inverse *B* = [[2, 2, 5], [2, 1, 4], [1, 0, 1]] has all integer entries. `decide` multiplies the matrices and checks it entry by entry.","notas":{"1":"The formula for the 3 × 3 determinant (`det_fin_three`), and `simp` does the calculations: 1.","2":"*A* · *B* is the identity…","3":"…and so is *B* · *A*: *B* is the inverse of *A*.","4":"*A* · (2, −1, 3) = (13, 13, −10): the chosen solution gives the right-hand sides.","5":"And the other way around: *B* · (13, 13, −10) returns the solution."}},"archivo":"datos/trazas/26-exercise-maker-5.json"}
```

- `!![…; …; …]` writes a matrix row by row, and `Matrix (Fin 3) (Fin 3) ℤ` is its type: 3 × 3 matrices of integers, with rows and columns numbered by `Fin 3` (Chapter 22).
- `*ᵥ` is “matrix times vector”. The notation needs `open Matrix`, and `![…]` writes a vector.
- `decide` works because you can check an equality of 3 × 3 integer matrices by doing the 9 calculations: it's decidable (Chapter 23).
- In Sage, `A.inverse()` gave the same *B*, but in QQ: “the inverse of a matrix over ZZ always lives in QQ”. Here *B* is written in ℤ from the start, and Lean checks that it works.

**Check:** *B* is exactly the `A.inverse()` that Sage printed, `[2 2 5; 2 1 4; 1 0 1]`.

## Step 6 · Any system with determinant ±1

**Aim:** prove that, for **any** 3 × 3 matrix of integers with determinant 1 or −1, and any vector *b* of integers, the system *A*·*x* = *b* has a unique integer solution.

```lean
import Mathlib

open Matrix

theorem only_solution (A : Matrix (Fin 3) (Fin 3) ℤ) (h : A.det = 1 ∨ A.det = -1)
    (b : Fin 3 → ℤ) : ∃! x, A *ᵥ x = b := by
  have hu : IsUnit A.det := by
    rcases h with h | h <;> rw [h] <;> simp
  refine ⟨A⁻¹ *ᵥ b, ?_, ?_⟩
  · show A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · intro y hy
    rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Determinant ±1, integer solution","etiqueta":"project · IsUnit · ∃! · A⁻¹","idea":"In the integers, 1 and −1 are the only numbers with an inverse: they're the **units**. If the determinant is a unit, the inverse of *A* exists inside ℤ, and *x* = *A*⁻¹·*b* is the solution, with integer entries and unique.","notas":{"1":"First, that the determinant is a unit of ℤ.","2":"In both cases: the determinant is replaced with 1 or with −1, and `simp` knows that both are units.","3":"The proposed solution is *A*⁻¹·*b*. That leaves two goals: that it's a solution, and that it's the only one.","4":"That it's a solution: you write the goal just as it is…","5":"…and *A*·(*A*⁻¹·*b*) = (*A*·*A*⁻¹)·*b* = I·*b* = *b*.","6":"That it's unique: let *y* be another solution, with `hy : A *ᵥ y = b`.","7":"Then *A*⁻¹·*b* = *A*⁻¹·(*A*·*y*) = (*A*⁻¹·*A*)·*y* = *y*."}},"archivo":"datos/trazas/26-exercise-maker-6.json"}
```

- `∃! x, P x` is “there exists a unique *x* with *P x*”. You prove it by giving the *x* and proving two things: that it satisfies *P*, and that any other one that satisfies it is equal to it.
- `IsUnit A.det` says that the determinant has an inverse **in ℤ**. Only 1 and −1 have one; a determinant of 2, for example, would give an inverse with halves. This is the deeper reason behind the maker: with det ±1, the solution has no fractions, whether you use Cramer's rule or Gaussian elimination.
- `A⁻¹` is Mathlib's inverse. For matrices whose determinant isn't a unit, Mathlib defines it as 0, by convention; that's why the theorems `mul_nonsing_inv` and `nonsing_inv_mul` ask for the hypothesis `hu`.
- The calculation is the one from class, using the associativity of the matrix product (`mulVec_mulVec`): *A*(*A*⁻¹*b*) = (*AA*⁻¹)*b*.

**Check:** the theorem holds for the *A* of step 5, and also for the matrix of size 3 that `random_matrix` made in the Sage book with `algorithm='unimodular'`, `[1 -1 -1; 1 0 -3; -1 3 -2]` (challenge 4).

::::{div}
:class: afondo
## In depth · The area between the parabola and the axis

The maker in Sage also made area exercises: the area between *y* = *a*(*x* − *r*₁)(*x* − *r*₂) and the axis, from *r*₁ to *r*₂, is |*a*|·*d*³/6, with *d* = *r*₂ − *r*₁. It checked this with `integrate` (Maxima) in one case. Here we prove it with the fundamental theorem of calculus, for any parabola.

```lean
import Mathlib

theorem area (a r s : ℝ) :
    ∫ x in r..s, a * (x - r) * (x - s) = -(a * (s - r) ^ 3 / 6) := by
  have h : ∀ x ∈ Set.uIcc r s,
      HasDerivAt (fun x => a * (x ^ 3 / 3 - (r + s) * x ^ 2 / 2 + r * s * x))
        (a * (x - r) * (x - s)) x := by
    rintro x -
    have h3 := hasDerivAt_pow 3 x
    have h2 := hasDerivAt_pow 2 x
    have h1 := hasDerivAt_id' x
    have := (((h3.div_const 3).sub ((h2.const_mul (r + s)).div_const 2)).add
      (h1.const_mul (r * s))).const_mul a
    convert this using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

example : ∫ x in (1 : ℝ)..4, 2 * (x - 1) * (x - 4) = -9 := by
  rw [area]
  norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The fundamental theorem, for any parabola","etiqueta":"in depth · integral · HasDerivAt · fundamental theorem","idea":"An antiderivative of *a*(*x* − *r*)(*x* − *s*) is *F*(*x*) = *a*(*x*³/3 − (*r* + *s*)*x*²/2 + *rs*·*x*). By the fundamental theorem of calculus, the integral is *F*(*s*) − *F*(*r*), and `ring` checks that this is −*a*(*s* − *r*)³/6.","notas":{"1":"First, that *F*′ = *f* on the whole interval.","2":"Any *x* in the interval (the dash discards the hypothesis that it's in there, which isn't needed).","3":"The derivative of *x*³…","4":"…the derivative of *x*²…","5":"…and the derivative of *x*.","6":"They're combined with the rules for sums and differences, and for multiplying and dividing by a constant (Chapter 19).","7":"The derivative we got and the one we want are the same function, written differently…","8":"…(this removes the arrows ↑ and simplifies the exponents)…","9":"…and `ring` checks it.","10":"The fundamental theorem: the integral is *F*(*s*) − *F*(*r*), if *F*′ = *f* and *f* is integrable.","11":"For integrability it's enough that *f* is continuous…","12":"…and `fun_prop` checks that it is.","13":"That leaves *F*(*s*) − *F*(*r*) = −*a*(*s* − *r*)³/6, which is pure algebra.","14":"The case from Sage: *a* = 2, roots 1 and 4.","15":"−2 · 3³/6 = −9."}},"archivo":"datos/trazas/26-exercise-maker-7.json"}
```

The proof follows the path you know from class: find an antiderivative, check that it is one, and apply the fundamental theorem of calculus.

- The antiderivative *F* is differentiated term by term with the rules of Chapter 19 (`hasDerivAt_pow`, `.div_const`, `.sub`, `.add`, `.const_mul`). `convert … using 1` leaves as the goal that the two derivatives, the one obtained and the one we want, are equal; after `push_cast`, which tidies up the exponents, it's an identity that `ring` closes.
- `intervalIntegral.integral_eq_sub_of_hasDerivAt` is the fundamental theorem of calculus in Mathlib: if *F*′ = *f* on the interval and *f* is integrable, ∫ₐᵇ *f* = *F*(*b*) − *F*(*a*). Integrability comes from continuity (`fun_prop`).
- The result is negative when *a* > 0: between the roots, the parabola is below the axis. That's why, in Sage, `integrate(...)` gave −9 and the area was 9. The area is the absolute value, |*a*|·*d*³/6.
::::

:::{admonition} The same idea in three languages
:class: seealso
The identity behind the maker's discriminant, *b*² − 4*ac* = (*a*(*r*₁ − *r*₂))², in the three systems (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
theorem discriminant (a r₁ r₂ : ℤ) :
    (-(a * (r₁ + r₂))) ^ 2 - 4 * a * (a * (r₁ * r₂)) = (a * (r₁ - r₂)) ^ 2 := by
  ring
```

```coq
(* Rocq (Coq) *)
Require Import ZArith.
Open Scope Z_scope.
Lemma disc (a r1 r2 : Z) :
  (-(a * (r1 + r2)))^2 - 4 * a * (a * (r1 * r2)) = (a * (r1 - r2))^2.
Proof. ring. Qed.
```

```isabelle
(* Isabelle *)
lemma disc: "(-(a * (r1 + r2)))^2 - 4 * a * (a * (r1 * r2)) = (a * (r1 - r2))^2"
  for a r1 r2 :: int
  by algebra
```

All three prove the identity with a single algebra tactic (`ring`, `ring`, `algebra`), because it's an equality of polynomials: you expand both sides and compare them. It's the heart of the maker, and in all three systems it holds for all integers at once.
:::

## Connections

- The SageMath book (Chapter 27) built the maker; this project proves that it does what it promises.
- `ring` (Chapter 14) for the identities; “or” and cases (Chapter 7) for “there are no other roots”; `positivity` (Chapter 13) for the positive discriminant.
- `Fin 3` as the indices of the matrices comes from Chapter 22, and `decide`, which checks them, comes from Chapter 23.
- The derivatives and `fun_prop` of the In depth section are the ones from Chapter 19.
- `<;>` in one line for several cases is Chapter 25 in action.

## What is still missing

The maker is proved correct. That leaves the other project from the SageMath book: **Toy RSA for the classroom**. There, with *n* = 61 · 53, *e* = 17 and *d* = 2753, the message 65 was encrypted as 2790 and decrypted back into 65. Sage checked it with a few messages. Why does decrypting **always** return the original message? The answer starts with Euler's theorem, and it's the last project: **RSA proved**.

## Challenges

1. **Another equation.** Prove with `ring` that 2(*x* − 3)(*x* + 5) = 2*x*² + 4*x* − 30.

2. **The discriminant of one case.** With *a* = 3, *r*₁ = 4 and *r*₂ = −5, calculate *b*² − 4*ac* with `norm_num`. Which square do you get?

3. **The double root.** Prove that, if *r*₁ = *r*₂ = *r*, the discriminant is 0.

4. **The unimodular matrix from Sage.** Prove that *U* = [[1, −1, −1], [1, 0, −3], [−1, 3, −2]] has determinant 1.

5. **A column of the inverse.** With *B* from step 5, prove that *B*·(1, 0, 0) = (2, 2, 1). Which system does that vector solve?

6. **Another area.** Use the theorem `area` to calculate ∫₋₁¹ 3(*x* + 1)(*x* − 1) d*x*. What is the area?

::::{div}
:class: afondo
7. **2 × 2 systems.** Adapt `only_solution` to 2 × 2 matrices of integers.

8. **Whole-number areas.** The maker looked for *a* and *d* with *a*·*d*³ a multiple of 6. Prove that, in that case, *a*·*d*³/6 (in ℝ) is an integer.
::::

## Answers

1. `example (x : ℤ) : 2 * (x - 3) * (x + 5) = 2 * x ^ 2 + 4 * x - 30 := by ring`.
2. `example : (-(3 * ((4 : ℤ) + -5))) ^ 2 - 4 * 3 * (3 * (4 * -5)) = 729 := by norm_num`. You get 729 = 27², and 27 = 3 · (4 − (−5)).
3. `example (a r : ℤ) : (-(a * (r + r))) ^ 2 - 4 * a * (a * (r * r)) = 0 := by ring`. With a double root, *a*(*r*₁ − *r*₂) = 0.
4. As in step 5:
   ```lean
   def U : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, -1; 1, 0, -3; -1, 3, -2]
   example : U.det = 1 := by simp [U, Matrix.det_fin_three]
   ```
5. `example : B *ᵥ ![1, 0, 0] = ![2, 2, 1] := by decide`. It's the solution of *A*·*x* = (1, 0, 0): the first column of the inverse.
6. `area 3 (-1) 1` gives −(3 · 2³/6) = −4. The area is 4.
7. The same proof, changing `Fin 3` to `Fin 2`:
   ```lean
   theorem only_solution2 (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1 ∨ A.det = -1)
       (b : Fin 2 → ℤ) : ∃! x, A *ᵥ x = b := by
     have hu : IsUnit A.det := by
       rcases h with h | h <;> rw [h] <;> simp
     refine ⟨A⁻¹ *ᵥ b, ?_, ?_⟩
     · show A *ᵥ (A⁻¹ *ᵥ b) = b
       rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
     · intro y hy
       rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
   ```
   (With `simp [Matrix.mulVec_mulVec, …]` instead of the `show` and the `rw`, it doesn't work for 2 × 2: `simp` expands the product into its four entries and gets lost.)

::::{div}
:class: afondo
8. If 6 ∣ *a*·*d*³, there's a *k* with *a*·*d*³ = 6*k*, and the area is *k*:
   ```lean
   example (a d : ℤ) (h : 6 ∣ a * d ^ 3) : ∃ k : ℤ, (a * d ^ 3 / 6 : ℝ) = k := by
     obtain ⟨k, hk⟩ := h
     refine ⟨k, ?_⟩
     have : (a : ℝ) * d ^ 3 = 6 * k := by exact_mod_cast hk
     rw [this]
     ring
   ```
::::
