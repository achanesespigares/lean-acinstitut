---
title: Continuity and derivatives
subtitle: Epsilon and delta, and the rules for derivatives, already proved
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

In high school, a function is continuous if “you can draw it without lifting your pencil”, and you calculate derivatives with rules: the derivative of *x*ⁿ is *nx*ⁿ⁻¹, the derivative of a sum is the sum of the derivatives, and so on up to the chain rule. It works very well for calculating.

But “without lifting your pencil” doesn't help you prove anything. The precise definition is the same idea as the limit of a sequence in Chapter 18, with *x* in place of *n*: for each margin ε in the outputs there is a margin δ in the inputs, so that if *x* is less than δ away from *a*, then *f*(*x*) is less than ε away from *f*(*a*). And the rules for derivatives aren't an act of faith: they're theorems, and in Mathlib they're all proved.

## The question

How do you write in Lean that a function is continuous? How do you prove it with ε and δ? And how do you work with derivatives: how do you calculate one, how do you use the rules?

## The idea

As in Chapter 18, first a definition of our own, written as is:

```lean
def ContAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε
```

And then what Mathlib already has:

| Concept | In Mathlib | Tactic or theorem |
|---|---|---|
| *f* continuous on all of ℝ | `Continuous f` | `fun_prop` |
| *f* has derivative *f′* at *a* | `HasDerivAt f f' a` | `hasDerivAt_pow`, `.fun_add`, `.const_mul`… |
| the derivative of *f* at *x* | `deriv f x` | `simp`, `deriv_fun_add` |
| *f* is ∪-shaped on a set | `ConvexOn ℝ s f` | `Even.convexOn_pow`… |

:::{important} A word about names: concave up and convex
In this book, as in most calculus classes, a function is **concave up** if it's ∪-shaped (*f*″ > 0) and **concave down** if it's ∩-shaped (*f*″ < 0). In more advanced mathematics the names change, and **in Mathlib too**: what we call concave up (∪-shaped), Mathlib calls `ConvexOn`, and what we call concave down (∩-shaped), it calls `ConcaveOn`. When one of those names shows up in Lean, think of the shape, not of the word.
:::

## Building it

### 1 · Continuity with ε and δ

:::{tip} Predict
For *f*(*x*) = 3*x* + 1, if you want *f*(*x*) to be less than ε away from *f*(*a*), how close to *a* does *x* have to be?
:::

```lean
import Mathlib

def ContAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε

example (a : ℝ) : ContAt (fun x => 3 * x + 1) a := by
  intro ε hε
  refine ⟨ε / 3, by positivity, ?_⟩
  intro x hx
  dsimp only
  rw [show 3 * x + 1 - (3 * a + 1) = 3 * (x - a) by ring, abs_mul]
  norm_num
  linarith
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A δ for each ε","etiqueta":"ε-δ · refine · δ = ε/3","idea":"The line 3*x* + 1 multiplies distances by 3: if *x* is less than δ away from *a*, *f*(*x*) is less than 3δ away from *f*(*a*). To make 3δ equal to ε, take δ = ε/3.","notas":{"1":"ε arrives: it's the margin in the outputs.","2":"You give the δ, ε/3, and leave a hole for the rest…","3":"…after checking that ε/3 > 0.","4":"An arbitrary *x*, with `hx : |x - a| < ε / 3`.","5":"The function is applied: the goal is `|3 * x + 1 - (3 * a + 1)| < ε`.","6":"The difference is changed to 3(*x* − *a*) and the absolute value of the product is split…","7":"…after checking with `ring` that the difference is 3(*x* − *a*). That leaves `|3| * |x - a| < ε`.","8":"|3| = 3: that leaves `3 * |x - a| < ε`.","9":"From |*x* − *a*| < ε/3, multiplying by 3."}},"archivo":"datos/trazas/19-continuity-1.json"}
```

- The definition has the same form as the one for limits in Chapter 18: ∀ ε, ∃ δ, ∀ *x*. The difference is that now the second quantifier comes with a condition of its own, δ > 0.
- `refine ⟨ε / 3, by positivity, ?_⟩` gives both the δ and the proof that it's positive, and leaves a hole `?_` for the rest. It's the `use` of Chapter 9 with more control.
- You find the δ by working backward, as on the board: you want 3|*x* − *a*| < ε, so |*x* − *a*| < ε/3 is enough.
- `abs_mul` says that |*xy*| = |*x*| · |*y*|. With that, the 3 moves outside the absolute value.

### 2 · Continuity with Mathlib: `fun_prop`

Proving with ε and δ that every single function is continuous would be exhausting. In practice you do it as in class: the familiar functions are continuous, and so are sums, products and compositions of continuous functions.

```lean
import Mathlib

example : Continuous (fun x : ℝ => x ^ 2 + 3 * x) := by
  fun_prop

example : Continuous (fun x : ℝ => Real.sin (x ^ 2)) := by
  fun_prop

example : Continuous (fun x : ℝ => Real.exp x * Real.cos x) := by
  fun_prop
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Continuous piece by piece","etiqueta":"Continuous · fun_prop","idea":"`fun_prop` breaks the function down into pieces (powers, sines, exponentials) and uses the fact that sums, products and compositions of continuous functions are continuous. It's the way you reason in class, made automatic.","notas":{"1":"A polynomial: the sum of a power and a multiple of *x*.","2":"A composition: the sine of *x*².","3":"A product: exponential times cosine."}},"archivo":"datos/trazas/19-continuity-2.json"}
```

- `Continuous f` is “*f* is continuous at every point”. It's Mathlib's version, and it's equivalent to our `ContAt f a` for every *a*.
- `fun_prop` is a tactic that reasons the way you do in class: it looks at how the function is built, checks that each piece is continuous and applies the rules for sums, products and compositions.
- It also works for other properties of functions, such as being differentiable (`Differentiable`). You'll see it in section 4.

### 3 · Derivatives

Mathlib has two ways of talking about derivatives. `HasDerivAt f f' a` says “*f* has derivative *f′* at the point *a*”, and it's a statement. `deriv f x` is “the derivative of *f* at *x*”, a number you can calculate.

```lean
import Mathlib

example (a : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * a) a := by
  have h := hasDerivAt_pow 2 a
  simpa using h

example : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
  ext x
  simp
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The derivative of xⁿ","etiqueta":"HasDerivAt · deriv","idea":"`hasDerivAt_pow` is the rule for *x*ⁿ, already proved: the derivative at *a* is *n*·*a*ⁿ⁻¹. With *n* = 2 you get ↑2 · *a*²⁻¹, and `simpa` turns it into 2*a*.","notas":{"1":"The power rule with *n* = 2: `h : HasDerivAt (fun x => x ^ 2) (↑2 * a ^ (2 - 1)) a`.","2":"`simpa` tidies up ↑2 · *a*²⁻¹ until it's 2*a*, and it matches the goal.","3":"Two functions are equal if they agree at every *x*: `⊢ deriv (fun x => x ^ 3) x = 3 * x ^ 2`.","4":"`simp` knows the derivative of powers."}},"archivo":"datos/trazas/19-continuity-3.json"}
```

- `hasDerivAt_pow n a` is the power rule: the derivative of *x*ⁿ at *a* is *n* · *a*ⁿ⁻¹. Lean writes it with an arrow, ↑*n*, because *n* is a natural number and the derivative is real.
- `simpa using h` simplifies the hypothesis (↑2 · *a*²⁻¹ = 2*a*) and uses it to close the goal.
- For `deriv`, which is a function, you prove the equality of functions point by point with `ext x` (Chapters 16 and 17). After that, `simp` knows how to differentiate powers.

### 4 · The rules for derivatives, and the ∪ shape

The derivative of a sum is the sum of the derivatives: in Mathlib, `.fun_add`. The derivative of a constant times a function is the constant times the derivative: `.const_mul`. With that you differentiate polynomials piece by piece.

```lean
import Mathlib

example (a : ℝ) : HasDerivAt (fun x => x ^ 2 + 3 * x) (2 * a + 3) a := by
  have h := (hasDerivAt_pow 2 a).fun_add ((hasDerivAt_id' a).const_mul 3)
  simpa using h

example (a : ℝ) : deriv (fun x : ℝ => x ^ 2 + 3 * x) a = 2 * a + 3 := by
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  simp

example : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
  exact even_two.convexOn_pow
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Piece by piece","etiqueta":"fun_add · deriv_fun_add · ConvexOn","idea":"You get the derivative of *x*² + 3*x* by adding the one for *x*² (power rule) and the one for 3*x* (3 times the derivative of *x*). And *x*² is ∪-shaped on all of ℝ: concave up in this book, `ConvexOn` in Mathlib.","notas":{"1":"The power plus 3 times the identity: `h : HasDerivAt (fun i => i ^ 2 + 3 * i) (↑2 * a ^ (2 - 1) + 3 * 1) a`.","2":"`simpa` turns the derivative into 2*a* + 3.","3":"The derivative of the sum is the sum of the derivatives, if both pieces are differentiable…","4":"…*x*², differentiable…","5":"…and so is 3*x*. That leaves `deriv (fun x => x ^ 2) a + deriv (HMul.hMul 3) a = 2 * a + 3`.","6":"`simp` calculates both derivatives and adds them.","7":"*x*² is ∪-shaped on all of ℝ. Mathlib says so for any even power."}},"archivo":"datos/trazas/19-continuity-4.json"}
```

- `hasDerivAt_id' a` says that the derivative of *x* is 1, and `.const_mul 3` multiplies it by 3. `.fun_add` adds two derivatives: it's the sum rule, already proved.
- With `deriv`, the sum rule is `deriv_fun_add`, which first asks for two proofs: that each term is differentiable. `fun_prop` gives them.
- `ConvexOn ℝ Set.univ f` is the ∪ shape on all of ℝ: the segment between two points of the graph never goes below the graph. **In this book, that's concave up.** Mathlib, like many texts, calls it convex.
- `Even.convexOn_pow` says that every even power, *x*², *x*⁴…, is ∪-shaped on all of ℝ. `even_two` is the proof that 2 is even.

::::{div}
:class: afondo
### 5 · *x*² is continuous, with ε and δ

For the line, δ = ε/3 was enough, because distances are always multiplied by 3. With *x*² it isn't like that: the farther *a* is from 0, the more distances get stretched. The δ has to depend on ε and also on *a*.

```lean
import Mathlib

def ContAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε

example (a : ℝ) : ContAt (fun x => x ^ 2) a := by
  intro ε hε
  refine ⟨min 1 (ε / (2 * |a| + 1)), by positivity, ?_⟩
  intro x hx
  have h1 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - a| < ε / (2 * |a| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have h3 : |x + a| ≤ 2 * |a| + 1 := by
    calc |x + a| = |(x - a) + 2 * a| := by ring_nf
      _ ≤ |x - a| + |2 * a| := abs_add_le _ _
      _ ≤ 1 + 2 * |a| := by rw [abs_mul]; norm_num; linarith
      _ = 2 * |a| + 1 := by ring
  dsimp only
  rw [show x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring, abs_mul]
  calc |x - a| * |x + a| ≤ |x - a| * (2 * |a| + 1) := by gcongr
    _ < ε / (2 * |a| + 1) * (2 * |a| + 1) := by gcongr
    _ = ε := by field_simp
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The δ also depends on a","etiqueta":"in depth · ε-δ · min","idea":"*x*² − *a*² = (*x* − *a*)(*x* + *a*). δ controls the first factor; the second has to be bounded. With |*x* − *a*| < 1, |*x* + *a*| ≤ 2|*a*| + 1, and δ = min(1, ε/(2|*a*| + 1)) is enough.","notas":{"1":"ε > 0 arrives.","2":"The δ is the smaller of two numbers: 1 and ε/(2|*a*| + 1)…","3":"…and `positivity` knows that the minimum of two positive numbers is positive.","4":"An *x* with |*x* − *a*| less than that minimum.","5":"Since the minimum is ≤ 1: |*x* − *a*| < 1.","6":"Since the minimum is ≤ ε/(2|*a*| + 1): |*x* − *a*| < ε/(2|*a*| + 1).","7":"The bound on the second factor: |*x* + *a*| ≤ 2|*a*| + 1…","8":"…through a chain:","9":"*x* + *a* = (*x* − *a*) + 2*a*,","10":"the triangle inequality and |2*a*| = 2|*a*|…","11":"…(|2| = 2)…","12":"…with |*x* − *a*| < 1,","13":"and the terms are put in order.","14":"The function is applied: `|x ^ 2 - a ^ 2| < ε`.","15":"*x*² − *a*² is factored and the absolute value is split…","16":"…(`ring` checks the factorization): `|x - a| * |x + a| < ε`.","17":"The final chain, link by link.","18":"|*x* + *a*| is replaced with its bound (`h3`).","19":"|*x* − *a*| is replaced with its own (`h2`); the factor 2|*a*| + 1 is positive.","20":"And the denominator cancels: ε."}},"archivo":"datos/trazas/19-continuity-5.json"}
```

The key is to factor: |*x*² − *a*²| = |*x* − *a*| · |*x* + *a*|. The first factor is small if δ is. You can't make the second one small, but you can **bound** it: if |*x* − *a*| < 1, then |*x* + *a*| = |(*x* − *a*) + 2*a*| ≤ 1 + 2|*a*| (the triangle inequality, `h3`).

That's why the δ is a minimum, `min 1 (ε / (2 * |a| + 1))`. The 1 guarantees the bound in `h3`; the ε/(2|*a*| + 1) keeps the product below ε. `min_le_left` and `min_le_right` give the two consequences: |*x* − *a*| < 1 and |*x* − *a*| < ε/(2|*a*| + 1).

The end is a chain (`calc`): |*x* − *a*| · |*x* + *a*| ≤ |*x* − *a*| · (2|*a*| + 1) < ε/(2|*a*| + 1) · (2|*a*| + 1) = ε. `gcongr` (Chapter 13) does the first two links, comparing piece by piece; `field_simp` does the last one: it cancels the denominator, which is positive.

It's the proof you do in your first year of college, and it isn't easy: here every step is in view, with its justification.
::::

:::{admonition} The same idea in three languages
:class: seealso
*f*(*x*) = 3*x* + 1 is continuous on all of ℝ, with each system's automatic tactic (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
example : Continuous (fun x : ℝ => 3 * x + 1) := by
  fun_prop
```

```coq
(* Rocq (Coq) *)
Require Import Reals.
Open Scope R_scope.
Lemma c : continuity (fun x => 3 * x + 1).
Proof.
  reg.
Qed.
```

```isabelle
(* Isabelle *)
lemma c: "continuous_on UNIV (\<lambda>x::real. 3 * x + 1)"
  by (intro continuous_intros)
```

All three do the same as in class: the function is a sum of a product and a constant, and all three pieces are continuous. In Rocq, `reg` (short for *regularity*) applies the continuity and differentiability rules from the library of real numbers. In Isabelle, `continuous_intros` is the collection of continuity rules (sum, product, constants, identity), and `intro` applies them until it's done.
:::

## Connections

- The ε-δ definition is the one for limits in Chapter 18 with a real *x* instead of a natural *n*; the tactics are the same.
- The inequalities of Chapter 13 (`abs_add_le`, `gcongr`, `linarith`) do the work in the ε-δ proofs.
- `ext` for showing that functions are equal comes from Chapters 16 and 17.
- Chapter 20 teaches you how to find theorems like `hasDerivAt_pow` or `Even.convexOn_pow` without knowing the name by heart.

## What is still missing

In this chapter and the previous one you've seen names like `hasDerivAt_pow`, `deriv_fun_add`, `Even.convexOn_pow` or `tendsto_one_div_add_atTop_nhds_zero_nat`. Mathlib has more than a hundred thousand theorems. How do you find the one you need? Do you have to know them by heart? No: there are tactics that search (`exact?`, `apply?`), a natural-language search engine and some rules for guessing the names. We'll see it in **Searching in Mathlib**.

## Exercises

1. **Another line.** Prove `ContAt (fun x => 5 * x - 2) a`. Which δ do you choose?

2. **A polynomial.** Prove `Continuous (fun x : ℝ => x ^ 3 - 2 * x + 1)`.

3. **The derivative of x³.** Prove `HasDerivAt (fun x => x ^ 3) (3 * a ^ 2) a` with `hasDerivAt_pow`.

4. **The constant.** Prove that the constant function *c* is continuous at every *a*, with the ε-δ definition. Which δ works?

5. **The sine.** What is the derivative of `Real.sin`? Look up the theorem `Real.deriv_sin` with `#check` and use it.

6. **Doubling.** If *f* is continuous at *a*, prove that 2*f* is too. What margin do you ask *f* for?

::::{div}
:class: afondo
7. **∪-shaped.** Prove `ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 4)`. In this book's terms, is *x*⁴ concave up or concave down?

8. **Why the minimum?** In section 5, what would go wrong if you took δ = ε/(2|*a*| + 1) without the minimum with 1?
::::

## Answers

1. δ = ε/5:
   ```lean
   example (a : ℝ) : ContAt (fun x => 5 * x - 2) a := by
     intro ε hε
     refine ⟨ε / 5, by positivity, ?_⟩
     intro x hx
     dsimp only
     rw [show 5 * x - 2 - (5 * a - 2) = 5 * (x - a) by ring, abs_mul]
     norm_num
     linarith
   ```
2. `fun_prop`.
3. `simpa using hasDerivAt_pow 3 a`.
4. Any δ works, because |*c* − *c*| = 0 < ε always:
   ```lean
   example (c a : ℝ) : ContAt (fun _ => c) a := by
     intro ε hε
     refine ⟨1, by norm_num, ?_⟩
     intro x hx
     simp
     exact hε
   ```
5. `Real.deriv_sin : deriv Real.sin = Real.cos`. You use it as is: `example : deriv Real.sin = Real.cos := Real.deriv_sin`.
6. You ask it for ε/2:
   ```lean
   example (f : ℝ → ℝ) (a : ℝ) (hf : ContAt f a) : ContAt (fun x => 2 * f x) a := by
     intro ε hε
     obtain ⟨δ, hδ, h⟩ := hf (ε / 2) (by positivity)
     refine ⟨δ, hδ, ?_⟩
     intro x hx
     have := h x hx
     dsimp only
     rw [show 2 * f x - 2 * f a = 2 * (f x - f a) by ring, abs_mul]
     norm_num
     linarith
   ```

::::{div}
:class: afondo
7. `exact (by decide : Even 4).convexOn_pow`. *x*⁴ is ∪-shaped, so in this book's terms it's **concave up** (Mathlib calls it convex: `ConvexOn`).
8. Without the 1 you couldn't bound |*x* + *a*|: if δ were large, *x* could be far from *a* and |*x* + *a*| wouldn't have to be ≤ 2|*a*| + 1. The minimum with 1 ensures that |*x* − *a*| < 1, which is what `h3` needs.
::::
