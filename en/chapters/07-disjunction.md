---
title: Disjunction and cases
subtitle: You prove an “or” by choosing a side, and you use it by reasoning by cases
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

“If *x*² = 4, then *x* = 2 or *x* = −2.” That “or” is different from the “and” of the previous chapter. With “and” you need both things. With “or” one is enough, and sometimes you don't know which.

This changes the way you reason. To **prove** an “or”, you have to choose a side and prove that one. To **use** it, since you don't know which of the two is true, you have to reason in both cases: “if *x* = 2, then…; if *x* = −2, then…”. It's the good old proof by cases.

## The question

How do you choose one side of an “or” in Lean? How do you split a proof into cases? And what happens when the cases don't come from any hypothesis, like “*n* is even or *n* is odd”?

## The idea

Disjunction has its two rules, just like implication and conjunction:

| Connective | You write | To prove it (in the goal) | To use it (in a hypothesis `h`) |
|---|---|---|---|
| *p* or *q* | `p ∨ q` | `left`: you prove *p*. `right`: you prove *q* | `rcases`: two goals, one with *p* and the other with *q* |

- You type `∨` as `\or`. It's the inclusive “or” of mathematics: `p ∨ q` is true if at least one of them is.
- `left` and `right` choose a side. If you choose the wrong one, the goal you're left with can't be proved.
- `rcases h with hp | hq` splits the proof in two: in one, `hp : p`; in the other, `hq : q`. Both goals are the same, and you have to close both of them.

:::{important} Cases that don't come from a hypothesis
Often you supply the cases yourself: *n* is even or odd, *a* ≤ *b* or *b* ≤ *a*, *x* satisfies something or it doesn't. Mathlib has those “ors” already proved, such as `Nat.even_or_odd n`. And `by_cases h : p` splits into “*p*” and “not *p*” for any statement.
:::

## Building it

### 1 · Proving an “or”: choosing a side

:::{tip} Predict
With `h : n = 3`, which side do you choose to prove `n = 3 ∨ n = 5`? What would happen with the other one?
:::

```lean
import Mathlib

example (n : ℕ) (h : n = 3) : n = 3 ∨ n = 5 := by
  left
  exact h

example : 2 ^ 10 > 1000 ∨ 2 ^ 10 < 1000 := by
  left
  norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"One side is enough","etiqueta":"∨ · left · right","idea":"To prove an “or”, you choose the side that is true. `left` keeps the one on the left and `right` the one on the right; the other one disappears.","notas":{"1":"`left`: of `n = 3 ∨ n = 5`, only `n = 3` remains.","2":"And that's exactly `h`.","3":"2¹⁰ = 1024: the true side is the one on the left.","4":"`norm_num` does the calculation."}},"archivo":"datos/trazas/07-disjunction-1.json"}
```

- `left` changes the goal `p ∨ q` to `p`, and `right` changes it to `q`. The other part of the “or” is forgotten.
- The choice is yours, and there's no going back: if you choose the false side, you're stuck with an impossible goal. In the first example, `right` would leave `n = 5`, and with `h : n = 3` there's no way to prove it.
- That's why it's a good idea to know which of the two sides is true before you choose. In the second example, you have to do the calculation: 2¹⁰ = 1024.

### 2 · Using an “or”: reasoning by cases

:::{tip} Predict
With `h : x = 2 ∨ x = -2`, how many goals will there be after `rcases h with h1 | h2`? What hypothesis will each one have?
:::

```lean
import Mathlib

example (x : ℝ) (h : x = 2 ∨ x = -2) : x ^ 2 = 4 := by
  rcases h with h1 | h2
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"If it's this one…, and if it's that one…","etiqueta":"∨ · rcases · two cases","idea":"We don't know which of the two is true, so we prove the goal in both cases. `rcases` splits the proof: in each case, one half of the “or” becomes a hypothesis.","notas":{"1":"Two equal goals, `x ^ 2 = 4`, with different hypotheses. Lean calls them `inl` (on the left) and `inr` (on the right).","2":"Case *x* = 2: that leaves `2 ^ 2 = 4`.","3":"A calculation.","4":"Case *x* = −2: that leaves `(-2) ^ 2 = 4`. Lean puts in the parentheses.","5":"Another calculation. Both cases are closed."}},"archivo":"datos/trazas/07-disjunction-2.json"}
```

- `rcases h with h1 | h2` turns one goal into two equal ones, and in each it puts one half of the “or” as a hypothesis. The bar `|` separates the two cases.
- The cases are called `inl` and `inr`, for *left injection* and *right injection*: the left side of the “or” and the right side.
- You work on each case under its own dot, as in Chapter 4.
- You can also write `obtain h1 | h2 := h`. It's the same tactic that took apart an “and” in Chapter 6, now with a bar instead of a comma.

### 3 · Cases you supply yourself

Many proofs start with “we consider two cases”, without any hypothesis asking for it. For example: the product of two consecutive natural numbers, *n*(*n* + 1), is always even. Why? Because *n* is even or odd, and it works in both cases.

```lean
import Mathlib

example (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right (n + 1)
  · exact h.add_one.mul_left n

example (n : ℕ) : n ≤ 5 ∨ n ≥ 6 := by
  by_cases h : n ≤ 5
  · left
    exact h
  · right
    omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"We consider two cases","etiqueta":"Nat.even_or_odd · by_cases","idea":"You use a theorem that says “*p* or *q*” with `rcases`, like a hypothesis. `by_cases h : p` splits any statement into two cases: *p* is true, or it isn't.","notas":{"1":"`Nat.even_or_odd n` is a theorem from Mathlib: `Even n ∨ Odd n`. Two cases.","2":"If *n* is even, *n* times anything is even: `h.mul_right (n + 1)`.","3":"If *n* is odd, *n* + 1 is even (`h.add_one`), and *n* times an even number is even (`.mul_left n`).","4":"The cases are called `pos` and `neg`. In `neg`, the hypothesis has a `¬` in front: “not”.","5":"Case `pos`: the left side.","6":"It's `h`.","7":"Case `neg`: the right side.","8":"`omega` knows that, if *n* isn't ≤ 5, then *n* ≥ 6."}},"archivo":"datos/trazas/07-disjunction-3.json"}
```

- `Nat.even_or_odd n` is a theorem from Mathlib that says `Even n ∨ Odd n`. A theorem that is an “or” is split with `rcases`, just like a hypothesis.
- `Even` and `Odd` mean just that. Their properties have names you can read: `h.mul_right` (“if *n* is even, so is *n* · *k*”), `h.add_one` (“if *n* is odd, *n* + 1 is even”), `.mul_left` (“if *m* is even, so is *k* · *m*”).
- `by_cases h : n ≤ 5` splits the proof into two cases, `pos` and `neg`. In the first, `h : n ≤ 5`. In the second, `h : ¬n ≤ 5`, which reads “it's not true that *n* ≤ 5”.
- `¬` is **negation**. We'll use it thoroughly in the next chapter. For now, `omega` knows how to translate `¬n ≤ 5` into `n > 5`.

### 4 · Putting the pieces together

```lean
import Mathlib

example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq

example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  rintro ⟨hp, hq | hr⟩
  · left
    exact ⟨hp, hq⟩
  · right
    exact ⟨hp, hr⟩
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Assume, separate, choose","etiqueta":"intro · rcases · rintro · left · right","idea":"First the arrow (`intro`), then the cases of the hypothesis (`rcases`), and in each case you choose the side of the goal. `rintro` does the first two things at once.","notas":{"1":"The goal is an arrow.","2":"The hypothesis is an “or”: two cases.","3":"If we have *p*, the goal `q ∨ p` is proved on the right…","4":"…with `hp`.","5":"If we have *q*, on the left…","6":"…with `hq`.","7":"`rintro ⟨hp, hq | hr⟩` assumes, separates the “and” and splits the “or”, all in one step: two cases.","8":"In the first case we have *p* and *q*: the left side.","10":"In the second, *p* and *r*: the right side."}},"archivo":"datos/trazas/07-disjunction-4.json"}
```

- In `p ∨ q → q ∨ p`, the “or” in the hypothesis is **used** (cases) and the one in the goal is **proved** (you choose a side). In each case, the side is different.
- `rintro` is `intro` with the patterns of `rcases`: `⟨hp, hq | hr⟩` says “separate the ‘and’ into `hp` and something else, and split that something else, which is an ‘or’, into cases”. It does on one line what would take three tactics.
- The second example is one direction of the **distributive property** of “and” over “or”. It's the same as the one for numbers, *a*(*b* + *c*) = *ab* + *ac*, with ∧ in place of the product and ∨ in place of the sum.

::::{div}
:class: afondo
### 5 · The excluded middle

`by_cases h : p` splits into “*p*” and “not *p*”, whatever *p* is. That assumes that every statement is either true or false, with no third possibility. Is that a rule of Lean's logic, or something more?

```lean
import Mathlib

theorem excluded_middle (p : Prop) : p ∨ ¬p := by
  by_cases h : p
  · left
    exact h
  · right
    exact h

#check Classical.em
#print axioms excluded_middle

theorem five (n : ℕ) : n ≤ 5 ∨ n ≥ 6 := by
  by_cases h : n ≤ 5
  · left; exact h
  · right; omega

#print axioms five
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Is every statement true or false?","etiqueta":"in depth · by_cases · Classical.em · axioms","idea":"`p ∨ ¬p` is the principle of the excluded middle. Lean proves it for any *p*, but `#print axioms` gives away that it takes an axiom: `Classical.choice`. For `n ≤ 5` it doesn't, because it can be calculated.","notas":{"1":"Two cases: *p* true or *p* false.","4":"In the `neg` case, the goal `¬p` is exactly the hypothesis."}},"archivo":"datos/trazas/07-disjunction-5.json"}
```

`excluded_middle` proves `p ∨ ¬p` for any proposition *p*: it's the **principle of the excluded middle**. Lean already has it under a name, `Classical.em` (for *excluded middle*), as `#check` says.

`#print axioms excluded_middle` answers `[propext, Classical.choice, Quot.sound]`. There it is, `Classical.choice`: to split **any** statement into “true” and “false”, Lean needs an axiom of **classical** logic. Without it, Lean's logic is **constructive**: to prove “*p* or *q*”, you have to know which of the two, and with an arbitrary *p* you don't.

`#print axioms five` answers `[propext, Quot.sound]`, without `Classical.choice`. With `n ≤ 5`, `by_cases` doesn't need the axiom: comparing two natural numbers is a calculation that always ends, so Lean can decide the case by calculating. We say that `n ≤ 5` is a **decidable** proposition.

The mathematics in a textbook uses classical logic without a second thought, and so does Mathlib. The difference shows in computer science: a constructive proof of “there exists an *x*…” contains a way of calculating that *x*. Part V comes back to the axioms.
::::

:::{admonition} The same idea in three languages
:class: seealso
“If *p* or *q*, then *q* or *p*” (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  rcases h with hp | hq
  · right; exact hp
  · left; exact hq
```

```coq
(* Rocq (Coq): destruct with a bar for the cases *)
Theorem swap_or : forall p q : Prop, p \/ q -> q \/ p.
Proof.
  intros p q h.
  destruct h as [hp | hq].
  - right. exact hp.
  - left. exact hq.
Qed.
```

```isabelle
(* Isabelle: disjE to use it, disjI1 and disjI2 to prove it *)
lemma "p | q --> q | p"
  apply (rule impI)
  apply (erule disjE)
  apply (rule disjI2)
  apply assumption
  apply (rule disjI1)
  apply assumption
  done
```

Rocq uses `left` and `right`, like Lean, and writes the cases with the same bar: `[hp | hq]`. In Isabelle, the rules are again named as in logic: `disjE` *eliminates* the disjunction (the cases) and `disjI1` and `disjI2` *introduce* it on one side or the other. After `erule disjE`, Isabelle shows the two subgoals: `p ⟹ q ∨ p` and `q ⟹ q ∨ p`.
:::

## Connections

- The “prove / use” table from Chapter 6 gains a row. With ∀ and ∃, in Chapter 9, it will be complete.
- `rcases` and `obtain` take apart an “and” with a comma and an “or” with a bar. In Chapter 0, `obtain ⟨k, hk⟩` took apart a “there exists”: Chapter 9 explains why it's written the same way.
- `by_cases` has brought in negation, `¬`. The next chapter studies it thoroughly.
- `Classical.choice` comes back in Part V, in **the kernel and the axioms**.

## What is still missing

In the `neg` case, `h : ¬n ≤ 5` appeared, and `omega` knew what to do with it. But what exactly is “not *p*” to Lean? How do you prove that something is **not** true? And how do you use a contradiction, the “if that were true, we'd end up with something impossible” of a proof by contradiction? We'll see it in **Negation and contradiction**.

## Exercises

1. **The other side.** With `h : n = 5`, prove `n = 3 ∨ n = 5`.

2. **By cases.** With `h : x = 1 ∨ x = 3` and `x : ℝ`, prove `x ^ 2 - 4 * x + 3 = 0`.

3. **Weakening.** With `hp : p`, prove `p ∨ q`. Do you need to know anything about *q*?

4. **Two roads to the same place.** With `hpr : p → r` and `hqr : q → r`, prove `p ∨ q → r` using `rintro`.

5. **The wrong side.** With `h : n = 3`, what happens if you prove `n = 3 ∨ n = 5` with `right` and `exact h`?

6. **Even or odd with remainders.** Can `omega` prove `n % 2 = 0 ∨ n % 2 = 1` for `n : ℕ`?

::::{div}
:class: afondo
7. **The maximum.** Prove `max a b ≥ a`, with `a b : ℝ`, by splitting into cases with `le_total a b`, which says `a ≤ b ∨ b ≤ a`. You can use `max_eq_right`, which says that if `a ≤ b` then `max a b = b`, and `max_eq_left`, the same with `b ≤ a`: then `max a b = a`.

8. **Decidable or not.** Why does `excluded_middle` depend on `Classical.choice` when `five` doesn't, if both are proved with `by_cases`?
::::

## Answers

1. `right` and `exact h`.
2. ```lean
   example (x : ℝ) (h : x = 1 ∨ x = 3) : x ^ 2 - 4 * x + 3 = 0 := by
     rcases h with h | h
     · rw [h]; norm_num
     · rw [h]; norm_num
   ```
   They're the two roots of *x*² − 4*x* + 3. You can use the same name, `h`, in both cases: each has its own context.
3. `left` and `exact hp`. You don't need to know anything about *q*: it could be false.
4. ```lean
   example (p q r : Prop) (hpr : p → r) (hqr : q → r) : p ∨ q → r := by
     rintro (hp | hq)
     · exact hpr hp
     · exact hqr hq
   ```
   With `rintro`, an “or” on its own is written in parentheses: `(hp | hq)`.
5. After `right`, the goal is `n = 5`, and `exact h` gives an error: `h` is a proof of `n = 3`, not of `n = 5` (Lean says *Type mismatch*). You're left with a goal that can't be proved.
6. Yes: `omega` proves it on its own, because it understands the remainder of a division by a fixed number.

::::{div}
:class: afondo
7. ```lean
   example (a b : ℝ) : max a b ≥ a := by
     rcases le_total a b with h | h
     · rw [max_eq_right h]
       exact h
     · rw [max_eq_left h]
   ```
   In the first case, `max a b` is `b`, and `b ≥ a` is `h`. In the second it's `a`, and `a ≥ a` closes by itself after `rw`.
8. `five` splits into cases on `n ≤ 5`, which can be checked by calculating: it's decidable, and `by_cases` uses that calculation. `excluded_middle` splits into cases on an arbitrary *p*, about which nothing is known; for that you need the excluded middle, which in Lean comes from the axiom `Classical.choice`.
::::
