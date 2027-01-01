---
title: Algebra with ring
subtitle: Expanding, simplifying and combining without getting a sign wrong
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

`ring` has shown up again and again: it closes the algebra at the end and nobody asks it any questions. When a proof gets to (*k* + 1)(*k* + 2) = *k*² + 3*k* + 2, we write `ring` and Lean accepts the goal.

On the board, that algebra is where most mistakes are made: a sign lost while expanding, a 2 forgotten in the cross term, a denominator crossed out without checking whether it's zero. `ring` doesn't make those mistakes. But it isn't magic either: it can do one very specific thing, and it helps to know what that is so you can understand when it fails.

## The question

Which equalities can `ring` prove, and which are beyond it? Why does it fail in the natural numbers with a subtraction, or with *x*/*x* = 1? What do you do with denominators? And how do you use the hypotheses in an algebraic calculation?

## The idea

`ring` proves the equalities that are true **in any commutative ring**: the ones that follow only from the properties of addition and multiplication (associative, commutative, distributive, identities, opposites). It does it like this: it expands both sides into a **normal form** (a polynomial with its terms in order) and compares them.

| Tactic | What it's for |
|---|---|
| `ring` | Identities of commutative rings: expand and compare |
| `ring_nf` | Putting both sides in normal form, even if they don't match |
| `field_simp` | Removing denominators, knowing they aren't zero |
| `linear_combination` | Equalities that follow from the hypotheses: a multiple of this one plus a multiple of that one |

:::{important} What ring doesn't know
`ring` doesn't use the hypotheses, it doesn't know that *x* ≠ 0, and it doesn't handle subtraction of natural numbers (which stops at 0: Chapter 1). If an equality depends on anything other than “being a commutative ring”, `ring` fails.
:::

## Building it

### 1 · Expand and compare

:::{tip} Predict
Will `ring` be able to prove *x*/2 + *x*/2 = *x* in the reals, even though there's a division?
:::

```lean
import Mathlib

example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example (a b : ℤ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

example (x : ℝ) : x / 2 + x / 2 = x := by
  ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The special products, in one word","etiqueta":"ring","idea":"`ring` expands each side into an ordered polynomial and compares. If they turn out the same, the equality is true in any commutative ring.","notas":{"1":"The square of a sum: the cross term, 2*ab*, isn't forgotten.","2":"Sum times difference: the cross terms, *ab* and −*ab*, cancel out.","3":"Dividing by 2 is multiplying by ½, which is a number: ½*x* + ½*x* = *x*."}},"archivo":"datos/trazas/14-ring-1.json"}
```

- The special products, and any other identity you can get by expanding, are proved with `ring`.
- It works the same in ℤ, ℚ, ℝ or ℂ: it doesn't depend on the numbers, only on the rules of addition and multiplication.
- Dividing by a specific number doesn't bother it either: *x*/2 is *x* · ½, and ½ + ½ = 1 is a calculation with numbers.
- `ring` doesn't search: it always does the same thing, expand and compare. That's why it rarely takes long and never gives different results from one day to the next.

### 2 · Where `ring` falls short

```lean
import Mathlib

example (a b : ℕ) : a + b - b = a := by
  ring

example (a b : ℕ) : a + b - b = a := by
  omega

example (x : ℝ) : x / x = 1 := by
  ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Two equalities that aren't ring identities","etiqueta":"ring · error","espera_error":true,"idea":"Subtraction of natural numbers isn't the one in a ring (2 − 5 = 0), and *x*/*x* = 1 is false if *x* = 0. Neither of them is a ring identity, so `ring` can't prove them.","notas":{"1":"It fails: in ℕ subtraction stops at 0, and it isn't the inverse operation of addition.","2":"`omega` does know about subtraction of natural numbers.","3":"It fails, and leaves the goal in normal form: `x * x⁻¹ = 1`. For `ring`, *x*⁻¹ is just another unknown."}},"archivo":"datos/trazas/14-ring-2.json"}
```

- In the natural numbers, subtraction stops at 0 when there isn't enough (Chapter 1). It isn't the subtraction of a ring, and `ring` doesn't treat it as one. For linear arithmetic in ℕ you have `omega`.
- *x*/*x* = 1 is false if *x* = 0: in Lean, 0/0 = 0. That's why `ring` can't prove it, and leaves the goal in its normal form, `x * x⁻¹ = 1`, with the inverse *x*⁻¹ as just another letter.
- When `ring` fails, it suggests `ring_nf`: put both sides in normal form and look at what's left. Often that's enough to see what's missing.

### 3 · Denominators: `field_simp`

To remove denominators you have to know they aren't zero, just as on the board. With those hypotheses, `field_simp` cross-multiplies and leaves an equality without fractions.

```lean
import Mathlib

example (x : ℝ) (hx : x ≠ 0) : x / x = 1 := by
  field_simp

example (x : ℝ) (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    1 / x + 1 / (x + 1) = (2 * x + 1) / (x * (x + 1)) := by
  field_simp
  ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Removing denominators, with permission","etiqueta":"field_simp · ring","idea":"`field_simp` checks in the hypotheses that the denominators aren't zero, cross-multiplies and leaves an equality of polynomials. `ring` finishes it off.","notas":{"1":"With `hx : x ≠ 0`, *x*/*x* simplifies to 1 and the goal closes by itself.","2":"No fractions: `x + 1 + x = x * 2 + 1`. It's the sum of fractions done with a common denominator.","3":"And that's already a ring identity."}},"archivo":"datos/trazas/14-ring-3.json"}
```

- `field_simp` takes from the hypotheses that *x* ≠ 0 and *x* + 1 ≠ 0. Without them it doesn't simplify: it won't cross out a denominator that could be zero.
- What it leaves is what we'd get by hand: put everything over a common denominator and keep the numerators, (*x* + 1) + *x* = 2*x* + 1.
- The pair `field_simp` + `ring` settles almost every identity with fractions: the first removes the denominators and the second does the algebra.

### 4 · Using the hypotheses: `linear_combination`

`ring` doesn't look at the hypotheses. But many algebraic calculations depend on them: “if *x* + *y* = 5 and *x* − *y* = 1, then *x* = 3”. By hand, we add the two equations and divide by 2. That's exactly what you tell `linear_combination`.

```lean
import Mathlib

example (x y : ℝ) (h1 : x + y = 5) (h2 : x - y = 1) : x = 3 := by
  linear_combination (h1 + h2) / 2

example (a b : ℝ) (h : a = b) : a ^ 2 = b ^ 2 := by
  linear_combination (a + b) * h
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A multiple of this equation plus a multiple of that one","etiqueta":"linear_combination","idea":"We give it the combination of hypotheses; `linear_combination` subtracts it from the goal and checks with `ring` that what's left is 0 = 0.","notas":{"1":"(*x* + *y*) + (*x* − *y*) = 5 + 1, and divided by 2: *x* = 3.","2":"The coefficients can be expressions: (*a* + *b*)(*a* − *b*) = *a*² − *b*²."}},"archivo":"datos/trazas/14-ring-4.json"}
```

- `linear_combination e` checks that “goal minus *e*” is a ring identity. The idea (which equations to combine and with what coefficients) comes from you; the algebra comes from `ring`.
- The coefficients don't have to be numbers. In the second example, multiplying *a* = *b* by *a* + *b* gives (*a* + *b*)*a* = (*a* + *b*)*b*, which once expanded is *a*² = *b*².
- If the combination isn't the right one, the error shows what's left over. With `linear_combination h1 + h2` (without dividing by 2), Lean says *ring failed* and leaves `3 - x = 0`: the combination is twice what it should be.
- It's the cousin of `linarith` (Chapter 13) for equalities: there Lean looks for the combination; here we give it, but the coefficients can be expressions, not just numbers.

::::{div}
:class: afondo
### 5 · What “a ring” is to `ring`

`ring` isn't limited to numbers: it works with any structure that has an addition and a multiplication with the usual properties. In Mathlib, that's a `CommRing` (commutative ring). If multiplication isn't commutative, as with matrices, it no longer works.

```lean
import Mathlib

example {R : Type*} [CommRing R] (a b : R) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example {R : Type*} [Ring R] (a b : R) : a * b = b * a := by
  ring

example {R : Type*} [Ring R] (a b : R) : (a + b) ^ 2 = a ^ 2 + a * b + b * a + b ^ 2 := by
  noncomm_ring

example (x : ℤ) : (x + 2) * (x - 3) = 0 := by
  ring_nf
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Rings with and without commutativity","etiqueta":"in depth · CommRing · noncomm_ring · ring_nf","espera_error":true,"idea":"`[CommRing R]` says “*R* is any commutative ring”. The identity holds for all of them at once. Without commutativity, (*a* + *b*)² has four terms: *ab* and *ba* don't combine.","notas":{"1":"One proof for ℤ, ℝ, polynomials, the integers modulo *n*… for every commutative ring.","2":"It fails: in an arbitrary ring, *ab* and *ba* can be different (matrices, for example). The message says that not even the normal form changes the goal.","3":"`noncomm_ring` expands without swapping factors: you get *ab* and *ba* separately.","4":"`ring_nf` doesn't prove anything: it writes the normal form, `-6 - x + x ^ 2 = 0`, and the goal stays open."}},"archivo":"datos/trazas/14-ring-5.json"}
```

`{R : Type*} [CommRing R]` reads: “let *R* be any type that is a commutative ring”. The proof with `ring` doesn't depend on which *R* it is, so it holds for all of them at once: integers, reals, polynomials, integers modulo *n*…

In a ring without commutativity, such as the 2 × 2 matrices, (*a* + *b*)² = *a*² + *ab* + *ba* + *b*², and *ab* + *ba* doesn't have to be 2*ab*. `ring` rejects `a * b = b * a` (the message mentions `ring_nf` because, when `ring` doesn't close the goal, it at least tries to normalize it, and here not even that changes it); `noncomm_ring` expands without swapping factors, and it does prove the four-term formula.

`ring_nf` shows the normal form that `ring` uses internally: the terms ordered by degree, starting with the constant term. For (*x* + 2)(*x* − 3) it writes −6 − *x* + *x*². Since it isn't a proof, the goal stays open and Lean gives the error for an unsolved goal.
::::

:::{admonition} The same idea in three languages
:class: seealso
(*a* + *b*)² = *a*² + 2*ab* + *b*² in the integers (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
example (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring
```

```coq
(* Rocq (Coq) *)
Require Import ZArith.
Open Scope Z_scope.
Lemma square : forall a b : Z, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2.
Proof.
  intros a b.
  ring.
Qed.
```

```isabelle
(* Isabelle *)
lemma square: "(a + b)^2 = a^2 + 2*a*b + (b::int)^2"
  by algebra
```

Rocq has the same tactic with the same name, `ring`, and the same limitation: in the natural numbers, `a + b - b = a` gives *not a valid ring equation*. Isabelle settles it with `algebra`, which works with polynomials; `by (simp add: power2_eq_square algebra_simps)`, which expands the square and puts the terms in order, works too. All three do the same thing internally: normal form and compare.
:::

## Connections

- `ring` closed the algebra in the inductions of Chapter 11 (Gauss's sum) and Chapter 12 (3 ∣ *n*³ + 2*n*).
- The truncated subtraction of natural numbers comes from Chapter 1; `omega` comes from Chapter 4.
- `linear_combination` is to equalities what `linarith` (Chapter 13) is to inequalities.
- Chapter 23 opens up `omega`, and Chapter 26 uses `ring` for the discriminant of the equation maker.

## What is still missing

In the integers modulo 5 (the remainders when you divide by 5), (*a* + *b*)⁵ = *a*⁵ + *b*⁵ is true. But `ring` doesn't prove it: it leaves `a * b ^ 4 * 5 + a ^ 2 * b ^ 3 * 10 + … = a ^ 5 + b ^ 5`, with the coefficients 5 and 10, which are equal to 0 there. It isn't an identity of all commutative rings: it's something special about counting modulo 5. Why is it true? And what does it have to do with Fermat's little theorem? We'll see it in **Congruences and Fermat**.

## Exercises

1. **The square of a difference.** Prove `(a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2` for integers *a*, *b*.

2. **The cube.** Prove `(x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1` in ℤ.

3. **Subtracting natural numbers.** Why doesn't `ring` prove `a + b - b = a` with `a b : ℕ`? Which tactic does it? What if *a* and *b* were integers?

4. **Thirds.** Prove `x / 3 + 2 * x / 3 = x` in the reals.

5. **Using the hypothesis.** With `h : x = 2 * y` (reals), prove `x ^ 2 = 4 * y ^ 2` with `linear_combination`. What coefficient do you give `h`?

6. **Simplifying.** With `hb : b ≠ 0`, prove `a / b * b = a`. What happens if you remove `hb`?

::::{div}
:class: afondo
7. **Sophie Germain.** Prove the identity *a*⁴ + 4*b*⁴ = (*a*² + 2*b*² + 2*ab*)(*a*² + 2*b*² − 2*ab*) in ℤ. Use it to explain why *n*⁴ + 4 isn't prime if *n* > 1.

8. **The normal form.** What does `ring_nf` write for `(x + 2) * (x - 3) = 0` with `x : ℤ`? In what order does it put the terms?
::::

## Answers

1. `ring`.
2. `ring`.
3. Because in ℕ subtraction stops at 0 and isn't the inverse operation of addition: it isn't a ring identity. `omega` does it. In ℤ, `ring` proves it.
4. `ring`: dividing by 3 is multiplying by ⅓, and ⅓ + ⅔ = 1.
5. ```lean
   example (x y : ℝ) (h : x = 2 * y) : x ^ 2 = 4 * y ^ 2 := by
     linear_combination (x + 2 * y) * h
   ```
   Multiplying *x* = 2*y* by *x* + 2*y* gives *x*² + 2*xy* = 2*xy* + 4*y*², which is the goal.
6. `field_simp`. Without `hb`, the equality can be false when *b* = 0 (*a*/0 · 0 = 0 in Lean), and `field_simp` can't simplify.

::::{div}
:class: afondo
7. `ring` proves it. With *a* = *n* and *b* = 1: *n*⁴ + 4 = (*n*² + 2*n* + 2)(*n*² − 2*n* + 2), and if *n* > 1 both factors are greater than 1 (the second is (*n* − 1)² + 1 ≥ 2).
8. `-6 - x + x ^ 2 = 0`: first the constant term and then the powers of *x* from lowest to highest degree, each with its coefficient.
::::
