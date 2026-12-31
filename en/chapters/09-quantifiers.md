---
title: For all and there exists
subtitle: Talking about every number, or about some number, and proving it
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

“For every real number *x*, *x*² ≥ 0.” “There exists a natural number *n* such that *n*² = 49.” Almost every interesting statement in mathematics has one of these two expressions, or both: the **quantifiers**.

We already know half of ∀: in Chapter 3, `intro n` said “let *n* be any natural number”. Two things are missing: the other half, using a hypothesis that holds for every number, and all of ∃. On the board you do it like this:

- To prove that something **exists**, you give an example and check it.
- If you **know** that something exists, you give it a name and work with it: “let *k* be such that *n* = 2*k*”.

## The question

How do you use a hypothesis “for every *x*” in Lean? How do you prove that there exists a number with a certain property? And how do you use a hypothesis that says one exists?

## The idea

With the quantifiers, the “prove / use” table is complete:

| | To prove it (in the goal) | To use it (in a hypothesis `h`) |
|---|---|---|
| `∀ x, P x` | `intro x`: “let *x* be arbitrary” | `h a`: the specific case `P a`. Or `specialize h a` |
| `∃ x, P x` | `use a`: you give the example *a*, and `P a` is left to prove | `obtain ⟨x, hx⟩ := h`: an *x* with a name, and `hx : P x` |

- You type `∀` as `\forall` and `∃` as `\exists`.
- `∀ x, P x` works like an implication: it's a machine that takes any *a* and gives you a proof of `P a`. That's why you use it by applying it, `h a`.
- `∃ x, P x` works like an “and”: an object **and** a proof that it has the property. That's why you take it apart with `obtain ⟨x, hx⟩`, in the same form as in Chapter 6.

:::{important} The object ∃ gives you is arbitrary
When you take `h : ∃ k, n = 2 * k` apart into `k` and `hk`, you know nothing about `k` except what `hk` says. You can't choose it: it's “a *k* that exists”. In `use a`, on the other hand, you're the one choosing the example.
:::

## Building it

### 1 · Using a “for all”

:::{tip} Predict
`hf` says that *f*(*x*) = 2*x* + 1 for every *x*. What is `hf 3`?
:::

```lean
import Mathlib

example (f : ℕ → ℕ) (hf : ∀ x, f x = 2 * x + 1) : f 3 = 7 := by
  rw [hf 3]

example (h : ∀ n : ℕ, n * 0 = 0) : 12345 * 0 = 0 := by
  specialize h 12345
  exact h
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"What holds for all holds for this one","etiqueta":"∀ · h a · specialize","idea":"You use a hypothesis “for every *x*” by giving it a specific value: `hf 3` is the equality for *x* = 3. `specialize` does the same and replaces the hypothesis with that case.","notas":{"1":"`hf 3` is `f 3 = 2 * 3 + 1`. `rw` changes `f 3` to `2 * 3 + 1`, and `2 * 3 + 1 = 7` is closed by calculating.","2":"`specialize h 12345` replaces `h`, which was about every *n*, with the case *n* = 12345.","3":"And that's exactly the goal."}},"archivo":"datos/trazas/09-quantifiers-1.json"}
```

- `hf 3` is the proof of `f 3 = 2 * 3 + 1`: what `hf` says for *x* = 3. You write it the way you apply a function, because a “for all” works like a function.
- `rw [hf 3]` uses that specific case to rewrite. `rw [hf]` works too: Lean looks in the goal for something of the form `f _` and fills in the blank by itself.
- `specialize h 12345` replaces `h` with its case for *n* = 12345. It's useful when you're going to use that case several times.

### 2 · Proving a “there exists”: giving an example

```lean
import Mathlib

example : ∃ n : ℕ, n * n = 49 := by
  use 7

example : Even 10 := by
  use 5
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"One example is enough","etiqueta":"∃ · use","idea":"To prove that there exists a number with a property, you give one. `use 7` proposes *n* = 7, and the goal becomes `7 * 7 = 49`, which `use` checks by calculating.","notas":{"1":"With *n* = 7 that leaves `7 * 7 = 49`. `use` tries `rfl` at the end, like `rw`, and closes it.","2":"`Even 10` means “there exists *r* such that 10 = *r* + *r*”. With *r* = 5, `10 = 5 + 5` closes by itself."}},"archivo":"datos/trazas/09-quantifiers-2.json"}
```

- `use 7` proposes the example. The goal `∃ n, n * n = 49` becomes `7 * 7 = 49`. Like `rw`, `use` tries `rfl` at the end, and here that closes it.
- If the example is a bad one, the goal stays open and can't be closed: with `use 8`, you'd be left with `8 * 8 = 49`, which is false.
- `Even 10` is a “there exists” in disguise. In Mathlib, `Even n` is defined as `∃ r, n = r + r`. That's why you prove it with `use`.

### 3 · Using a “there exists”: giving it a name

:::{tip} Predict
From `ha : Even a`, what does `obtain ⟨x, hx⟩ := ha` get?
:::

```lean
import Mathlib

example (a b : ℕ) (ha : Even a) (hb : Even b) : Even (a + b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  use x + y
  rw [hx, hy]
  ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The sum of two even numbers is even","etiqueta":"∃ · obtain · use · ring","idea":"You get the numbers the hypotheses give (*a* = *x* + *x*, *b* = *y* + *y*), you propose the example for the goal (*x* + *y*) and you check it with algebra.","notas":{"1":"“Since *a* is even, let *x* be such that *a* = *x* + *x*.” `ha` disappears, and `x` and `hx` appear.","2":"The same with *b*.","3":"The goal asks for an *r* with *a* + *b* = *r* + *r*. We propose *r* = *x* + *y*.","4":"We replace *a* and *b* with their values.","5":"What's left is an algebraic equality: `ring` checks it."}},"archivo":"datos/trazas/09-quantifiers-3.json"}
```

- `obtain ⟨x, hx⟩ := ha` does what you do on the board: “let *x* be such that *a* = *x* + *x*”. `ha` disappears from the panel, and `x : ℕ` and `hx : a = x + x` appear.
- Now the goal, `Even (a + b)`, asks for its own example. From what we know, it's *x* + *y*: `use x + y`.
- That leaves `a + b = x + y + (x + y)`. With `rw [hx, hy]` and `ring`, it's algebra.
- The order matters: first you get the numbers out of the hypotheses, and then you use them to build the example for the goal. You couldn't do it the other way around: before `obtain`, `x` and `y` don't exist.

### 4 · Quantifiers together

With two quantifiers, the order changes everything. “For every *n* there exists an *m* greater than *n*” is true: every number has a bigger one. “There exists an *n* greater than or equal to every *m*” is false: there is no largest natural number.

```lean
import Mathlib

example : ∀ n : ℕ, ∃ m, m > n := by
  intro n
  use n + 1
  omega

example : ¬ ∃ n : ℕ, ∀ m : ℕ, m ≤ n := by
  intro ⟨n, hn⟩
  have h := hn (n + 1)
  omega

example : ¬ ∀ n : ℕ, n ≤ 10 := by
  push Not
  use 11
  norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The order of the quantifiers","etiqueta":"∀∃ · ¬∃∀ · push Not","idea":"Each quantifier is handled with its own rule, from the outside in. In the second example, assuming that there is a largest natural number leads to a contradiction.","notas":{"1":"First the ∀: let *n* be arbitrary.","2":"The *m* depends on *n*: we propose *n* + 1.","4":"We assume there is an *n* greater than or equal to all of them. `intro` takes it apart: the *n* and the property `hn`.","5":"`hn` holds for every *m*: we use it with *m* = *n* + 1.","6":"*n* + 1 ≤ *n* is impossible.","7":"“Not all of them are ≤ 10” becomes “some number is > 10”.","8":"For example, 11."}},"archivo":"datos/trazas/09-quantifiers-4.json"}
```

- In `∀ n, ∃ m, m > n`, you choose the *m* **after** you know *n*, so it can depend on it: *m* = *n* + 1.
- In `∃ n, ∀ m, m ≤ n`, the same *n* would have to work for every *m* at once. To show that it doesn't exist, you assume it does (`intro ⟨n, hn⟩`, which also takes the “there exists” apart) and use `hn` with *m* = *n* + 1.
- `have h := hn (n + 1)` adds the specific case to the panel under a name, without removing `hn`.
- `push Not` knows how to negate quantifiers: “it's not true that all of them satisfy *P*” becomes “there exists one that doesn't satisfy *P*”. And the other way around: “there isn't any that satisfies *P*” becomes “all of them fail to satisfy *P*”.

::::{div}
:class: afondo
### 5 · A “there exists” is a pair

`obtain ⟨x, hx⟩` takes apart an “and” the same way as a “there exists”. Is that a coincidence?

```lean
import Mathlib

example : ∃ n : ℕ, n * n = 49 := ⟨7, rfl⟩

#check (⟨7, rfl⟩ : ∃ n : ℕ, n * n = 49)
#check @Exists.intro
#check Even
#print Even
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A witness and its certificate","etiqueta":"in depth · ⟨ , ⟩ · Exists.intro","idea":"A proof of `∃ x, P x` is a pair: an object, the **witness**, and a proof that it satisfies `P`. You can write it directly between angle brackets, like an “and”.","notas":{}},"archivo":"datos/trazas/09-quantifiers-5.json"}
```

The first example doesn't use tactics: the proof is the pair `⟨7, rfl⟩`. The 7 is the **witness**, the number that exists. `rfl` is the proof that `7 * 7 = 49`. `#check` confirms that this pair is `Exists.intro 7 rfl`, a proof of `∃ n, n * n = 49`.

`#check @Exists.intro` gives its full type: `∀ {α : Sort u_1} {p : α → Prop} (w : α), p w → Exists p`. It reads: given a witness `w` and a proof of `p w`, you have a proof that one exists. It's the only way to build a “there exists”, and that's why there's only one way to use it: get the witness and its proof out.

The difference from “and” is subtle, and it lies in the type of the second piece. In `p ∧ q`, the second proof doesn't depend on the first. In `∃ x, P x`, the second piece is a proof of `P x`, and its type depends on the witness *x*. It's a **dependent pair**, and Part V explains what that means.

`#print Even` shows the definition: `fun {α} [Add α] a => ∃ r, a = r + r`. `Even` works for any type with addition, not just for the natural numbers, and internally it's a “there exists”.
::::

:::{admonition} The same idea in three languages
:class: seealso
“The sum of two even numbers is even”, with even written as “there exists *k* such that *a* = 2*k*” (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: obtain to use ∃, use to prove it
example (a b : ℕ) (ha : ∃ k, a = 2 * k) (hb : ∃ k, b = 2 * k) :
    ∃ k, a + b = 2 * k := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  use x + y
  rw [hx, hy]
  ring
```

```coq
(* Rocq (Coq): the patterns [x hx] take each hypothesis apart as it comes in; exists gives the witness *)
Require Import Lia.
Theorem sum_of_evens : forall a b : nat,
  (exists k, a = 2 * k) -> (exists k, b = 2 * k) -> exists k, a + b = 2 * k.
Proof.
  intros a b [x hx] [y hy].
  exists (x + y).
  lia.
Qed.
```

```isabelle
(* Isabelle: exE to use ∃, exI to prove it *)
lemma "(EX k. a = 2 * k) ==> (EX k. b = 2 * k) ==> EX k. a + b = 2 * (k::nat)"
  apply (erule exE)
  apply (erule exE)
  apply (rule_tac x = "k + ka" in exI)
  apply simp
  done
```

In Rocq, `intros a b [x hx] [y hy]` takes the two “there exists” apart while introducing them, and `exists (x + y)` is Lean's `use`. Isabelle gives the rules names once again: `exE` eliminates the “there exists” and `exI` introduces it with the witness you give it. After the two `exE`, Isabelle calls the witnesses `k` and `ka`, and writes the goal as `⋀k ka. ⟦a = 2 * k; b = 2 * ka⟧ ⟹ ∃k. a + b = 2 * k`. The `⋀` is its internal “for all”: the witnesses are arbitrary.
:::

## Connections

- The “prove / use” table is complete: →, ∧, ∨, ¬, ∀ and ∃. With it you can start any proof: the form of the goal tells you the first step.
- The first proof in the book, in Chapter 0, used `obtain ⟨k, hk⟩ := h` and `use 2 * k ^ 2` on `Even`. Now you can understand every line.
- “For all” as a function comes back in Part V, in **propositions as types**. And ∃ as a dependent pair comes back in **dependent types and universes**.
- Definitions with nested ∀ and ∃, like the one for a limit (“for every ε > 0 there exists *N* such that…”), come in Part IV.

## What is still missing

We can now prove almost any logical statement. But many proofs are, above all, a chain of equalities: *a* = *b* = *c* = … = *z*. You can do it with `rw`, but you end up with a list of steps that doesn't look like the calculation you'd write on the board. Is there a way to write the chain as is, with the justification for each step? We'll see it in **Equality and `calc`**.

## Exercises

1. **An example.** Prove `∃ n : ℕ, n + 5 = 12`.

2. **A specific case.** With `hg : ∀ x, g x = x ^ 2` and `g : ℝ → ℝ`, prove `g 3 = 9`.

3. **Odd plus one.** Prove that, if *n* is odd, *n* + 1 is even. In Mathlib, `Odd n` is `∃ m, n = 2 * m + 1`.

4. **Two conditions.** Prove `∃ x : ℝ, x ^ 2 = 4 ∧ x < 0`.

5. **There's always a bigger one.** Prove `∀ x : ℝ, ∃ y, y > x`.

6. **The wrong example.** What happens if you prove `∃ n : ℕ, n * n = 50` starting with `use 7`?

::::{div}
:class: afondo
7. **Not all.** Prove `¬ ∀ n : ℕ, Even n` with `push Not`.

8. **None.** Prove `¬ ∃ n : ℕ, n + 1 = 0` with `rintro`.
::::

## Answers

1. `use 7`: that leaves `7 + 5 = 12`, which closes by itself.
2. ```lean
   example (g : ℝ → ℝ) (hg : ∀ x, g x = x ^ 2) : g 3 = 9 := by
     rw [hg]
     norm_num
   ```
   After `rw [hg]`, the goal is `3 ^ 2 = 9`, and `norm_num` does the calculation (in ℝ, the `rfl` that `rw` tries isn't enough).
3. ```lean
   example (n : ℕ) (hn : Odd n) : Even (n + 1) := by
     obtain ⟨k, hk⟩ := hn
     use k + 1
     rw [hk]
     ring
   ```
   If *n* = 2*k* + 1, then *n* + 1 = (*k* + 1) + (*k* + 1). Instead of `rw` and `ring`, you can also use `omega`.
4. `use -2` and `norm_num`: after `use`, that leaves `(-2) ^ 2 = 4 ∧ -2 < 0`, and `norm_num` checks both parts.
5. ```lean
   example : ∀ x : ℝ, ∃ y, y > x := by
     intro x
     use x + 1
     linarith
   ```
6. You're left with the goal `7 * 7 = 50`, which is false, and Lean gives an error: *unsolved goals*. 50 isn't a perfect square: no example works, and the statement is false.

::::{div}
:class: afondo
7. ```lean
   example : ¬ ∀ n : ℕ, Even n := by
     push Not
     use 1
     decide
   ```
   `push Not` changes the goal to `∃ n, Odd n`: in the natural numbers, “not even” is rewritten as “odd”. With *n* = 1, `decide` checks that 1 is odd.
8. ```lean
   example : ¬ ∃ n : ℕ, n + 1 = 0 := by
     rintro ⟨n, hn⟩
     omega
   ```
   `rintro` assumes the “there exists” and takes it apart: `n` and `hn : n + 1 = 0`. In the natural numbers, *n* + 1 is never 0.
::::
