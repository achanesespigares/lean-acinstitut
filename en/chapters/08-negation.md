---
title: Negation and contradiction
subtitle: “Not” means “it would lead to a contradiction”
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

How do you prove that something is **not** true? For example, that 2 + 2 isn't 5, that there is no natural number whose square is 2, or that √2 isn't a fraction. You can't check it case by case: you have to show that, if it were true, you'd end up with something impossible.

This is **proof by contradiction**, one of the oldest proof techniques: “suppose it is; then… and that's a contradiction. So it isn't”. Euclid used it in his proof that there are infinitely many primes.

In the previous chapter, `by_cases` brought in a hypothesis with a `¬` in front, and `omega` knew what to do with it. Now it's time to see what `¬` is to Lean.

## The question

What does “not *p*” mean to Lean? How do you prove it, and how do you use it? And how do you write a proof by contradiction in Lean?

## The idea

For Lean, “not *p*” is an implication: **`¬p` means `p → False`**. “Not *p*” means “if *p*, then something impossible”.

- `False` is the false proposition: the one that has no proof. If you ever get a proof of `False`, something in the hypotheses is contradictory.
- Since `¬p` is an arrow, you prove it with `intro`: you assume *p* and reach `False`.
- And you use it like an arrow: with `hnp : ¬p` and `hp : p`, `hnp hp` is a proof of `False`.
- `a ≠ b` is `¬(a = b)`: “*a* is not equal to *b*”.

| | To prove it (in the goal) | To use it (in a hypothesis) |
|---|---|---|
| `¬p` | `intro hp`: you assume *p*, and the goal becomes `False` | `hnp hp : False`, if you also have `hp : p` |
| `False` | You can't: you have to find a contradiction | `exfalso` or `contradiction`: from something false, anything follows |

:::{important} Proof by contradiction
To prove *p* by contradiction, you write `by_contra h`: Lean puts `h : ¬p` among the hypotheses and changes the goal to `False`. You have to reach a contradiction.
:::

## Building it

### 1 · Proving that something isn't true

:::{tip} Predict
The goal is `¬(2 + 2 = 5)`. What goal is left after `intro h`?
:::

```lean
import Mathlib

example : ¬ (2 + 2 = 5) := by
  intro h
  norm_num at h

example (n : ℕ) (h : n = 3) : n ≠ 4 := by
  intro h4
  rw [h] at h4
  norm_num at h4
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"If that were true, it would be absurd","etiqueta":"¬ · ≠ · intro · False","idea":"`¬p` is `p → False`. You prove it like any arrow: with `intro`, which assumes *p* and leaves the goal `False`. Then you have to find the contradiction.","notas":{"1":"We suppose that 2 + 2 = 5. The goal becomes `False`: we have to show that this is absurd.","2":"`norm_num at h` calculates 2 + 2 and sees that `h` is false. A false hypothesis closes the goal.","3":"`n ≠ 4` is `¬(n = 4)`: we assume `n = 4`.","4":"With `h`, the hypothesis `h4` now says `3 = 4`.","5":"`3 = 4` is false: contradiction."}},"archivo":"datos/trazas/08-negation-1.json"}
```

- After `intro h`, the panel has `h : 2 + 2 = 5` and the goal is `False`. You can't prove `False` directly: you have to find something contradictory in the hypotheses.
- `norm_num at h` calculates in the hypothesis. `2 + 2 = 5` turns into something false, and when a hypothesis is false, the goal closes by itself: from a false hypothesis you can deduce anything.
- You type `≠` as `\ne`. `n ≠ 4` is a negation, so it also starts with `intro`.

### 2 · Using a negation: from something false, anything follows

If you have `hp : p` and `hnp : ¬p` at the same time, your hypotheses contradict each other. And with contradictory hypotheses you can prove **any** goal, even one that has nothing to do with them.

```lean
import Mathlib

example (p q : Prop) (hp : p) (hnp : ¬p) : q := by
  exfalso
  exact hnp hp

example (p q : Prop) (hp : p) (hnp : ¬p) : q := by
  contradiction

example (n : ℕ) (h1 : n < 3) (h2 : n > 5) : n = 100 := by
  omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Hypotheses that contradict each other","etiqueta":"exfalso · contradiction · omega","idea":"If the hypotheses contradict each other, the goal doesn't matter. `exfalso` changes it to `False`, and `hnp hp` is a proof of `False`. `contradiction` looks for the contradiction on its own.","notas":{"1":"`exfalso`: instead of *q*, we'll prove `False`. If we reach something impossible, any goal is proved.","2":"`hnp : ¬p` is `p → False`. Applied to `hp`, it gives `False`.","3":"`contradiction` finds `hp` and `hnp` and closes the goal in one step.","4":"*n* < 3 and *n* > 5 can't both be true. `omega` sees it, and that's why it can even prove *n* = 100."}},"archivo":"datos/trazas/08-negation-2.json"}
```

- `exfalso` changes any goal to `False`. It's the principle that **from something false, anything follows** (*ex falso quodlibet*, which is where the name comes from).
- `hnp hp` is a proof of `False`: `hnp` is an arrow `p → False`, applied to `hp`. It's the same as `h hp` in Chapter 6.
- `contradiction` looks among the hypotheses for a pair `p` and `¬p`, or for a hypothesis that is clearly false, and closes the goal.
- `omega` also reasons this way: with *n* < 3 and *n* > 5, it sees that no *n* is possible, and proves whatever you like.

### 3 · Proof by contradiction

:::{tip} Predict
To prove *n* ≤ 3 knowing that *n* · *n* ≤ 9, what do you assume in a proof by contradiction?
:::

```lean
import Mathlib

example (n : ℕ) (h : n * n ≤ 9) : n ≤ 3 := by
  by_contra hc
  push Not at hc
  nlinarith
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Suppose not","etiqueta":"by_contra · push Not · nlinarith","idea":"`by_contra hc` assumes the opposite of the goal and asks you to reach `False`. `push Not` rewrites the negation in a more useful way.","notas":{"1":"“Suppose that *n* is not ≤ 3.” The goal becomes `False`.","2":"`¬n ≤ 3` is the same as `3 < n`: `push Not` rewrites it.","3":"If *n* > 3, then *n* · *n* > 9, which contradicts `h`. `nlinarith` multiplies the inequalities and finds the contradiction."}},"archivo":"datos/trazas/08-negation-3.json"}
```

- `by_contra hc` is proof by contradiction: it adds `hc : ¬n ≤ 3` to the hypotheses and changes the goal to `False`.
- `push Not at hc` pushes the negation inward until it disappears: `¬n ≤ 3` becomes `3 < n`. With inequalities, you can swap a negation for the opposite inequality.
- `nlinarith` is `linarith` with products: it multiplies the hypotheses by each other and looks for the contradiction. From 3 < *n*, it gets that *n* · *n* > 9, which contradicts `h`.
- In Lean books and forums you'll see `push_neg` instead of `push Not`. It's the earlier name: in this book's version of Mathlib it still works, but Lean warns you that it's deprecated and suggests `push Not`.

### 4 · Negating compound statements

What is “not (*p* or *q*)”? In plain English: neither *p* nor *q*. These are **De Morgan's laws**, and in Lean you prove them with what you already know.

```lean
import Mathlib

example (p q : Prop) : ¬(p ∨ q) → ¬p ∧ ¬q := by
  intro h
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)

example (x y : ℝ) (h : ¬(x ≤ y)) : y < x := by
  push Not at h
  exact h

example (p q : Prop) (h : ¬(p ∧ q)) : p → ¬q := by
  push Not at h
  exact h
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Neither one nor the other","etiqueta":"De Morgan · Or.inl · push Not","idea":"From “not (*p* or *q*)” you get “not *p*” and “not *q*”: if we had *p*, we'd have *p* or *q*, which contradicts the hypothesis. `push Not` does these transformations on its own.","notas":{"1":"We assume `¬(p ∨ q)`.","2":"There are two negations to prove.","3":"For `¬p`: we assume *p*…","4":"…and then `Or.inl hp` is a proof of `p ∨ q`, which contradicts `h`.","5":"The same with *q*…","6":"…on the right: `Or.inr hq`.","7":"“It's not true that *x* ≤ *y*” becomes “*y* < *x*”.","9":"“It's not true that *p* and *q*” becomes “if *p*, then not *q*”."}},"archivo":"datos/trazas/08-negation-4.json"}
```

- `Or.inl hp` builds `p ∨ q` from `hp : p`: it's the `left` of Chapter 7, written as an expression. `Or.inr` is `right`.
- For each `¬`, the same recipe: `intro` and look for the contradiction. Here the contradiction is with `h`.
- `push Not` knows De Morgan's laws and the rules for inequalities. It turns `¬(x ≤ y)` into `y < x`, and `¬(p ∧ q)` into `p → ¬q`, which reads “if *p*, then not *q*”.

::::{div}
:class: afondo
### 5 · Double negation

“It's not true that it isn't raining” means “it's raining”. Does Lean see it the same way?

```lean
import Mathlib

theorem double_not (p : Prop) (hp : p) : ¬¬p := by
  intro hnp
  exact hnp hp

theorem drop_double_not (p : Prop) (h : ¬¬p) : p := by
  by_contra hnp
  exact h hnp

#print axioms double_not
#print axioms drop_double_not
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Two “nots” cancel out… with an axiom","etiqueta":"in depth · ¬¬ · by_contra · axioms","idea":"From *p* you get ¬¬*p* with nothing extra. The other way around, from ¬¬*p* to *p*, you need proof by contradiction, and `#print axioms` gives away that it uses `Classical.choice`.","notas":{"1":"`¬¬p` is `¬p → False`: we assume `¬p`…","2":"…and with `hp` we reach `False`.","3":"To drop the double negation you need `by_contra`: we assume `¬p`…","4":"…and `h : ¬¬p` applied to that gives `False`."}},"archivo":"datos/trazas/08-negation-5.json"}
```

The two proofs are almost the same: two lines each, and both end by applying a negation to a proof of what it denies. But `#print axioms` tells them apart:

- `'double_not' does not depend on any axioms`: going from *p* to ¬¬*p* is pure logic, with no axioms.
- `'drop_double_not' depends on axioms: [propext, Classical.choice, Quot.sound]`: going from ¬¬*p* to *p* needs `Classical.choice`.

The culprit is `by_contra`. For an arbitrary *p*, assuming ¬*p* and reaching an absurdity doesn't give you a proof of *p*: it only tells you that ¬*p* is impossible. Concluding *p* from that is precisely the excluded middle of Chapter 7, and in Lean it comes from that axiom.

With a decidable *p*, such as `n ≤ 3`, `by_contra` doesn't need it: Lean can check *p* by calculating. The same proof with `n ≤ 3` instead of *p* doesn't depend on any axiom. The same thing happens with the other De Morgan law: `¬p ∨ ¬q → ¬(p ∧ q)` works without axioms, but `¬(p ∧ q) → ¬p ∨ ¬q` needs `Classical.choice` (Exercises 7 and 8).
::::

:::{admonition} The same idea in three languages
:class: seealso
The **contrapositive**: if *p* implies *q*, and not *q*, then not *p* (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: ¬p is p → False, so you start with intro
example (p q : Prop) (hpq : p → q) (hnq : ¬q) : ¬p := by
  intro hp
  exact hnq (hpq hp)
```

```coq
(* Rocq (Coq): ~p is also p -> False *)
Theorem contrapositive : forall p q : Prop, (p -> q) -> ~q -> ~p.
Proof.
  intros p q hpq hnq hp.
  apply hnq.
  apply hpq.
  exact hp.
Qed.
```

```isabelle
(* Isabelle: notI to prove a negation, notE to use it *)
lemma "(p --> q) ==> ~q ==> ~p"
  apply (rule notI)
  apply (erule notE)
  apply (erule mp)
  apply assumption
  done
```

In Rocq, `~p` is also `p -> False`, and `intros` goes all the way to `hp`: the panel is left with the goal `False`, just as in Lean. Isabelle handles negation with its own rules: `notI` *introduces* it (it leaves the goal `False` with *p* as a hypothesis) and `notE` *eliminates* it. After `rule notI`, the subgoal is `⟦p ⟶ q; ¬q; p⟧ ⟹ False`.
:::

## Connections

- The “prove / use” table gains two rows, `¬` and `False`. Negation doesn't come with new rules: it's an arrow, and you handle it with the rules from Chapter 6.
- `by_cases` and `by_contra` depend on the excluded middle when the proposition can't be decided by calculating. It's the same boundary between classical and constructive logic as in Chapter 7.
- `push Not` comes back in the next chapter, where it will negate “for all” and “there exists”: “not all” becomes “some don't”.
- `nlinarith` and `linarith` will be back in Chapter 13, on inequalities.

## What is still missing

We've negated “and”, “or” and inequalities. But many theorems are about **all** numbers, or say that some number **exists**. How do you prove that there is a number with a certain property? How do you use a hypothesis “for every *n*”? And what does “not all numbers are even” mean? We'll see it in **For all and there exists**.

## Exercises

1. **A false inequality.** Prove `¬(3 < 2)` with `intro`.

2. **Different.** Prove `(7 : ℕ) ≠ 8` with a single tactic.

3. **The contrapositive.** With `hpq : p → q` and `hnq : ¬q`, prove `¬p`.

4. **Impossible, so anything goes.** With `x : ℝ` and `h : x ^ 2 < 0`, prove `x = 17`. You can use `sq_nonneg x`, which says `0 ≤ x ^ 2`.

5. **No solution.** Prove that `2 * n = 7` is impossible in the natural numbers: with that hypothesis, prove `False`.

6. **Non-contradiction.** Prove `¬(p ∧ ¬p)`: nothing is true and false at the same time.

::::{div}
:class: afondo
7. **De Morgan, the easy part.** Prove `¬p ∨ ¬q → ¬(p ∧ q)` with `rintro`. Does it depend on any axiom?

8. **De Morgan, the classical part.** Prove `¬(p ∧ q) → ¬p ∨ ¬q`. Why do you need `by_cases`?
::::

## Answers

1. ```lean
   example : ¬ (3 < 2) := by
     intro h
     norm_num at h
   ```
2. `decide`: comparing two specific numbers is a calculation.
3. ```lean
   example (p q : Prop) (hpq : p → q) (hnq : ¬q) : ¬p := by
     intro hp
     exact hnq (hpq hp)
   ```
4. ```lean
   example (x : ℝ) (h : x ^ 2 < 0) : x = 17 := by
     have := sq_nonneg x
     linarith
   ```
   `0 ≤ x ^ 2` and `x ^ 2 < 0` contradict each other, and `linarith` sees it. The goal `x = 17` doesn't matter: from contradictory hypotheses, anything follows.
5. `omega`: it knows that 2*n* is even and 7 isn't.
6. ```lean
   example (p : Prop) : ¬(p ∧ ¬p) := by
     intro ⟨hp, hnp⟩
     exact hnp hp
   ```

::::{div}
:class: afondo
7. ```lean
   example (p q : Prop) : ¬p ∨ ¬q → ¬(p ∧ q) := by
     rintro (hnp | hnq) ⟨hp, hq⟩
     · exact hnp hp
     · exact hnq hq
   ```
   `rintro` assumes the “or” (two cases) and, since the goal is a negation, it also assumes `p ∧ q` and separates it. It doesn't use any axiom: there's no `by_cases` and no `by_contra`.
8. ```lean
   theorem dm (p q : Prop) : ¬(p ∧ q) → ¬p ∨ ¬q := by
     intro h
     by_cases hp : p
     · right
       intro hq
       exact h ⟨hp, hq⟩
     · left
       exact hp
   ```
   To choose a side in `¬p ∨ ¬q` you have to know whether *p* is true or not, and for an arbitrary *p* you don't. `by_cases` decides it with the excluded middle: `#print axioms dm` answers `[propext, Classical.choice, Quot.sound]`.
::::
