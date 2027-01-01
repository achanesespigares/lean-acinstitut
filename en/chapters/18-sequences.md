---
title: Sequences and limits
subtitle: Epsilon, N and three quantifiers in a row, without fear
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

1, ½, ⅓, ¼, ⅕… The numbers get closer and closer to 0. On the board we say that the sequence *aₙ* = 1/(*n* + 1) “tends to 0”, we draw little dots hugging the axis more and more tightly, and we move on. There are rules for calculating limits: the limit of a sum is the sum of the limits, 1/*n* goes to 0, and that's enough almost every time.

But what exactly does “getting closer” mean? In the nineteenth century, Cauchy and Weierstrass gave a precise answer, the one we use today: however small a margin ε you choose, from some term *N* onward every term is less than ε away from the limit. Three quantifiers in a row: for every ε, there exists *N*, for every *n* ≥ *N*. It's the definition that gives first-year college students the most trouble, and in Lean it becomes very concrete, because each quantifier is a step you can see in the panel.

## The question

How do you write in Lean that a sequence tends to a limit? How do you prove that 1/(*n* + 1) tends to 0, or that the limit of a sum is the sum of the limits? And what does Mathlib already have?

## The idea

A sequence of real numbers is a function `a : ℕ → ℝ`: each *n* gets a number *aₙ*. And “*a* approaches *L*” is this definition, written as is:

```lean
def Approaches (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε
```

| Piece | How to read it | Tactic |
|---|---|---|
| `∀ ε > 0` | let ε be any positive margin | `intro ε hε` |
| `∃ N : ℕ` | there is a term such that… | `use N` (we give it) |
| `∀ n ≥ N` | …from there on, every term… | `intro n hn` |
| `\|a n - L\| < ε` | …is less than ε away from *L* | the calculation |

:::{important} N depends on ε
First comes ε, and then you have to find *N*. The smaller ε is, the farther you have to go: for 1/(*n* + 1) and ε = 0.01, you need *N* = 100. The creative part of each proof is finding *N* in terms of ε; the rest is taking the quantifiers apart.
:::

## Building it

### 1 · The definition, with the simplest sequence

```lean
import Mathlib

def Approaches (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

example : Approaches (fun _ => 5) 5 := by
  intro ε hε
  use 0
  intro n hn
  simp
  exact hε
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The constant sequence","etiqueta":"Approaches · intro · use","idea":"The sequence 5, 5, 5… approaches 5: all its terms are at distance 0 from 5, which is less than any positive ε. Any *N* works; we take 0.","notas":{"1":"The margin ε arrives, with `hε : ε > 0`.","2":"The term from which it holds: here any one will do, so 0.","3":"An arbitrary term *n* from 0 onward. That leaves `|(fun x => 5) n - 5| < ε`.","4":"`simp` applies the function and does the calculation: |5 − 5| = 0. That leaves `0 < ε`.","5":"Which is exactly `hε`."}},"archivo":"datos/trazas/18-sequences-1.json"}
```

- `def Approaches` defines a new property, a `Prop`, with two pieces of data: the sequence and the limit. From here on, `Approaches a L` is a statement like any other.
- You take the three quantifiers apart in order: `intro ε hε` (the ∀), `use 0` (the ∃) and `intro n hn` (the second ∀). It's Chapter 9, three times in a row.
- `fun _ => 5` is the sequence whose every term is 5. The underscore says that the value of *n* isn't used.
- What's left, |5 − 5| < ε, is 0 < ε, which is the hypothesis.

### 2 · 1/(*n* + 1) tends to 0

:::{tip} Predict
Given ε, from which term on is 1/(*n* + 1) < ε? Solve for *n*.
:::

```lean
import Mathlib

def Approaches (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

example : Approaches (fun n => 1 / ((n : ℝ) + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  use N
  intro n hn
  dsimp only
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / ε < n + 1 := by linarith
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at h1
  linarith
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Finding N in terms of ε","etiqueta":"ε-N · Archimedes · div_lt_iff₀","idea":"1/(*n* + 1) < ε is equivalent to *n* + 1 > 1/ε. So an *N* greater than 1/ε is enough, and there always is one: that's the Archimedean property. The rest is handling the inequalities with care.","notas":{"1":"ε > 0 arrives.","2":"A natural number *N* greater than 1/ε: `hN : 1 / ε < ↑N`. The Archimedean property says that it exists.","3":"That's our *N*.","4":"A term *n* ≥ *N*.","5":"The function is applied: the goal becomes `|1 / (↑n + 1) - 0| < ε`.","6":"*N* ≤ *n* as natural numbers, moved to the reals…","7":"…with `exact_mod_cast`, which takes care of the ↑ arrows.","8":"Chaining: 1/ε < *N* ≤ *n* < *n* + 1…","9":"…which `linarith` checks.","10":"The − 0 and the absolute value go away, because the number is positive…","11":"…which `positivity` checks. That leaves `1 / (↑n + 1) < ε`.","12":"The denominator goes to the other side, multiplying…","13":"…because it's positive: 1 < ε · (*n* + 1).","14":"The same in `h1`: 1 < (*n* + 1) · ε.","15":"Both say the same thing, with the factors in a different order."}},"archivo":"datos/trazas/18-sequences-2.json"}
```

- The *N* comes from solving: 1/(*n* + 1) < ε ⇔ *n* + 1 > 1/ε. Taking a natural number *N* greater than 1/ε is enough.
- It isn't obvious that such an *N* exists: that's the **Archimedean property** of the reals (there are no “infinitely large” real numbers). In Mathlib it's called `exists_nat_gt`.
- The arrow ↑ appears because *N* and *n* are natural numbers and ε is real (Chapter 13). `exact_mod_cast` moves *N* ≤ *n* from the natural numbers to the reals.
- `div_lt_iff₀` is the rule for moving a positive denominator to the other side by multiplying: *a*/*c* < *b* ⇔ *a* < *b* · *c*. The `₀` in the name marks the lemmas for structures with a zero, like fields, and that's why there's a condition: *c* > 0.
- It's the longest proof so far, but each line is a step you'd write on the board. The hard part is choosing *N*; everything else is inequalities.

### 3 · The limit of a sum

You use the rule “the limit of the sum is the sum of the limits” without thinking. Its proof has a trick that shows up all over analysis: splitting up the margin, ε/2 for each sequence.

```lean
import Mathlib

def Approaches (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

example (a b : ℕ → ℝ) (L M : ℝ) (ha : Approaches a L) (hb : Approaches b M) :
    Approaches (fun n => a n + b n) (L + M) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by linarith)
  use max N₁ N₂
  intro n hn
  have e₁ := h₁ n (le_of_max_le_left hn)
  have e₂ := h₂ n (le_of_max_le_right hn)
  calc |a n + b n - (L + M)| = |(a n - L) + (b n - M)| := by ring_nf
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"ε/2 for each one","etiqueta":"ε/2 · max · triangle inequality","idea":"You ask each sequence to get within ε/2, you wait until both have done it (the larger of the two *N*s) and the triangle inequality adds up the margins: ε/2 + ε/2 = ε.","notas":{"1":"ε > 0 arrives.","2":"You use the hypothesis about *a* with the margin ε/2: it gives an *N*₁…","3":"…and first you have to see that ε/2 > 0.","4":"The same with *b*: it gives an *N*₂…","5":"…with the same margin ε/2.","6":"You have to wait for both: the larger of *N*₁ and *N*₂.","7":"A term *n* from there onward.","8":"Since *n* ≥ max(*N*₁, *N*₂) ≥ *N*₁: `e₁ : |a n - L| < ε / 2`.","9":"And since *n* ≥ *N*₂: `e₂ : |b n - M| < ε / 2`.","10":"The chain you'd write on the board, link by link.","11":"Regrouping: (*aₙ* − *L*) + (*bₙ* − *M*).","12":"Adding the margins from `e₁` and `e₂`.","13":"ε/2 + ε/2 = ε."}},"archivo":"datos/trazas/18-sequences-3.json"}
```

- `ha (ε / 2) (by linarith)` uses the hypothesis “*a* approaches *L*” with a specific margin, ε/2. In exchange, you have to give the proof that ε/2 > 0.
- Each sequence gives its own *N*, and they don't have to match. From `max N₁ N₂` onward both things hold at once. `le_of_max_le_left` says that if *n* ≥ max(*N*₁, *N*₂), then *n* ≥ *N*₁.
- The key step is the **triangle inequality**, |*x* + *y*| ≤ |*x*| + |*y*| (`abs_add_le`, Exercise 8 of Chapter 13). With it, the error of the sum is at most the sum of the errors.
- `calc` (Chapter 10) leaves the chain just as you'd write it on the board, with the justification for each link next to it.

### 4 · Mathlib's version

Mathlib doesn't use `Approaches`. It uses a much more general notion, `Filter.Tendsto`, which works just as well for sequences, functions, limits at infinity or one-sided limits. For sequences of reals, a theorem translates it into our definition.

```lean
import Mathlib

open Filter Topology

def Approaches (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

example (a : ℕ → ℝ) (L : ℝ) : Tendsto a atTop (𝓝 L) ↔ Approaches a L := by
  rw [Metric.tendsto_atTop]
  simp only [Real.dist_eq]
  rfl

example : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

example : Tendsto (fun n : ℕ => 3 + 1 / ((n : ℝ) + 1)) atTop (𝓝 3) := by
  have h := (tendsto_const_nhds (x := (3 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Tendsto is our Approaches","etiqueta":"Tendsto · atTop · 𝓝","idea":"`Tendsto a atTop (𝓝 L)` reads “*a* tends to *L* as *n* goes to infinity”. `Metric.tendsto_atTop` turns it into ε-*N*, with the distance instead of the absolute value. And the rules for limits are already proved.","notas":{"1":"Mathlib's definition, translated: `∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) L < ε`.","2":"In the reals, the distance is the absolute value of the difference.","3":"And now it is, letter for letter, our `Approaches`.","4":"Section 2, in one line: Mathlib already has it.","5":"A constant plus something that tends to 0: `.add` adds the limits. You get 3 + 0…","6":"…and `simpa` simplifies it to 3."}},"archivo":"datos/trazas/18-sequences-4.json"}
```

- `atTop` means “as *n* gets large” and `𝓝 L` is “the neighborhoods of *L*”. `Tendsto a atTop (𝓝 L)` is “*a* takes what is very far along to somewhere near *L*”. To write `𝓝` you need `open Topology`; you type it as `\nhds`.
- `Metric.tendsto_atTop` translates that into ε-*N*, with `dist (a n) L`. In the reals, `Real.dist_eq` says that this distance is |*aₙ* − *L*|, and what's left is exactly our definition.
- Section 2 is in Mathlib under the name `tendsto_one_div_add_atTop_nhds_zero_nat`. And section 3 is `Filter.Tendsto.add`: with `.add` you add two limits without repeating the ε/2 trick.
- `(x := (3 : ℝ))` tells Lean that the constant is the real number 3. Without that annotation, Lean doesn't know what type it is and gets stuck.

::::{div}
:class: afondo
### 5 · The limit is unique

A sequence can't tend to two different numbers. It seems obvious, but it has to be proved: if it tended to both *L* and *M*, from some term onward it would be close to both of them at once, and that's impossible if they're apart.

```lean
import Mathlib

def Approaches (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

theorem limit_unique (a : ℕ → ℝ) (L M : ℝ) (hL : Approaches a L) (hM : Approaches a M) : L = M := by
  by_contra h
  have hd : 0 < |L - M| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨N₁, h₁⟩ := hL (|L - M| / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hM (|L - M| / 2) (by linarith)
  have e₁ := h₁ (max N₁ N₂) (le_max_left _ _)
  have e₂ := h₂ (max N₁ N₂) (le_max_right _ _)
  have t := abs_sub_le L (a (max N₁ N₂)) M
  rw [abs_sub_comm] at e₁
  linarith
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"You can't be close to two places","etiqueta":"in depth · uniqueness · by contradiction","idea":"If *L* ≠ *M*, you take as the margin half the distance between them. A term far enough along would be within that margin of both *L* and *M*, and by the triangle inequality the distance between *L* and *M* would be less than itself. That's a contradiction.","notas":{"1":"We suppose *L* ≠ *M*. We have to reach `False`.","2":"Then the distance between them, |*L* − *M*|, is positive.","3":"The margin: half that distance. From *N*₁ onward, *a* is closer than that to *L*…","4":"…(and half of a positive number is positive)…","5":"…and to *M* from *N*₂ onward.","6":"(The same for the second margin.)","7":"Term number max(*N*₁, *N*₂) is close to *L*…","8":"…and close to *M*.","9":"Triangle inequality: |*L* − *M*| ≤ |*L* − *aₙ*| + |*aₙ* − *M*|.","10":"We flip `e₁`: |*L* − *aₙ*| < |*L* − *M*|/2.","11":"Adding: |*L* − *M*| < |*L* − *M*|. A contradiction."}},"archivo":"datos/trazas/18-sequences-5.json"}
```

The proof is by contradiction (Chapter 8): you suppose *L* ≠ *M* and look for a contradiction. The margin is a clever choice, *d*/2, where *d* = |*L* − *M*| is the distance between the two supposed limits.

Term number max(*N*₁, *N*₂) is less than *d*/2 from *L* and less than *d*/2 from *M*. The triangle inequality, in the form `abs_sub_le` (|*x* − *z*| ≤ |*x* − *y*| + |*y* − *z*|), then says that *d* < *d*/2 + *d*/2 = *d*. And *d* < *d* is impossible: `linarith` finds the contradiction.

`abs_sub_comm` flips a subtraction inside an absolute value, |*x* − *y*| = |*y* − *x*|, so that `e₁` fits what the triangle inequality asks for.

In Mathlib, uniqueness is `tendsto_nhds_unique`, and it holds far beyond sequences of reals: in any space where two different points can be separated.
::::

:::{admonition} The same idea in three languages
:class: seealso
The constant sequence 5, 5, 5… tends to 5, with each library's ε-*N* definition (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean (with the Approaches from this chapter)
example : Approaches (fun _ => 5) 5 := by
  intro ε hε
  use 0
  intro n hn
  simp
  exact hε
```

```coq
(* Rocq (Coq) *)
Require Import Reals.
Open Scope R_scope.
Lemma const_seq : Un_cv (fun _ => 5) 5.
Proof.
  intros eps heps.
  exists 0%nat.
  intros n hn.
  unfold R_dist.
  rewrite Rminus_diag_eq by reflexivity.
  rewrite Rabs_R0.
  exact heps.
Qed.
```

```isabelle
(* Isabelle *)
lemma const_seq: "(\<lambda>n. (5::real)) \<longlonglongrightarrow> 5"
  apply (rule LIMSEQ_I)
  apply simp
  done
```

All three use the same definition, the one by Cauchy and Weierstrass. In Rocq it's called `Un_cv` and it measures the distance with `R_dist`; the proof is the one in Lean, step by step: ε, *N* = 0, *n*, and the calculation 5 − 5 = 0. In Isabelle, the long arrow (in the file, `\<longlonglongrightarrow>`) is the limit of a sequence, and the rule `LIMSEQ_I` turns it into ε-*N*; then `simp` does the calculation and finds the *N* on its own.
:::

## Connections

- The definition is a chain ∀ ∃ ∀ (Chapter 9), and each proof takes it apart with `intro`, `use` and `intro`.
- The inequalities of Chapter 13 (`linarith`, `positivity`, the triangle inequality) do almost all the work, and the arrow ↑ from the natural numbers to the reals comes from there too.
- Uniqueness is a proof by contradiction, as in Chapter 8.
- A sequence is a function from ℕ to ℝ (Chapter 17). Chapter 19 changes ℕ to ℝ: continuous functions.

## What is still missing

A function is continuous if, as *x* gets close to *a*, *f*(*x*) gets close to *f*(*a*). It's the same idea as the limit of a sequence, but with a real *x* instead of a natural *n*: an ε for *f* and a δ for *x*. How do you prove that *x*² is continuous? And what is a derivative to Lean? We'll see it in **Continuity and derivatives**.

## Exercises

1. **Another constant.** Prove `Approaches (fun _ => -2) (-2)`.

2. **Adding 1.** If *a* tends to *L*, prove that *aₙ* + 1 tends to *L* + 1. Hint: the same *N* works; rewrite *aₙ* + 1 − (*L* + 1) as *aₙ* − *L*.

3. **Doubling.** If *a* tends to *L*, prove that 2*aₙ* tends to 2*L*. What margin do you ask *a* for?

4. **A specific N.** For 1/(*n* + 1) and ε = 0.01, does *N* = 100 work? Check with `norm_num` that 1/(100 + 1) < 0.01.

5. **Shifting by one.** If *a* tends to *L*, prove that *aₙ*₊₁ also tends to *L*.

6. **With Mathlib.** Which theorem in Mathlib says that 1/(*n* + 1) tends to 0? Use it with `exact`.

::::{div}
:class: afondo
7. **The opposite.** If *a* tends to *L*, prove that −*aₙ* tends to −*L*.

8. **Uniqueness in Mathlib.** Look up the theorem `tendsto_nhds_unique` with `#check`. What hypothesis does it require about the space?
::::

## Answers

1. `intro ε hε`, `use 0`, `intro n hn`, `simp`, `exact hε`.
2. ```lean
   example (a : ℕ → ℝ) (L : ℝ) (ha : Approaches a L) : Approaches (fun n => a n + 1) (L + 1) := by
     intro ε hε
     obtain ⟨N, hN⟩ := ha ε hε
     use N
     intro n hn
     have h := hN n hn
     rwa [show a n + 1 - (L + 1) = a n - L by ring]
   ```
   `rwa` rewrites and closes the goal with the hypothesis `h`.
3. You ask it for ε/2:
   ```lean
   example (a : ℕ → ℝ) (L : ℝ) (ha : Approaches a L) : Approaches (fun n => 2 * a n) (2 * L) := by
     intro ε hε
     obtain ⟨N, hN⟩ := ha (ε / 2) (by linarith)
     use N
     intro n hn
     have h := hN n hn
     rw [show 2 * a n - 2 * L = 2 * (a n - L) by ring, abs_mul]
     norm_num
     linarith
   ```
4. Yes: `example : (1 : ℝ) / (100 + 1) < 0.01 := by norm_num`. And for *n* ≥ 100, 1/(*n* + 1) ≤ 1/101 < 0.01.
5. The same *N*: if *n* ≥ *N*, then *n* + 1 ≥ *N* too.
   ```lean
   example (a : ℕ → ℝ) (L : ℝ) (ha : Approaches a L) : Approaches (fun n => a (n + 1)) L := by
     intro ε hε
     obtain ⟨N, hN⟩ := ha ε hε
     use N
     intro n hn
     exact hN (n + 1) (by omega)
   ```
6. `exact tendsto_one_div_add_atTop_nhds_zero_nat`.

::::{div}
:class: afondo
7. ```lean
   example (a : ℕ → ℝ) (L : ℝ) (ha : Approaches a L) : Approaches (fun n => -a n) (-L) := by
     intro ε hε
     obtain ⟨N, hN⟩ := ha ε hε
     use N
     intro n hn
     have h := hN n hn
     rwa [show -a n - -L = -(a n - L) by ring, abs_neg]
   ```
8. `tendsto_nhds_unique : Tendsto f l (𝓝 a) → Tendsto f l (𝓝 b) → a = b`, with `[T2Space X]` (a Hausdorff space: two different points have disjoint neighborhoods) and `[l.NeBot]` (the filter isn't trivial). Both hold here: ℝ is a Hausdorff space, and `atTop` on ℕ isn't trivial.
::::
