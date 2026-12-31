---
title: Implication and conjunction
subtitle: “If… then…” and “and”, the two most used pieces of logic
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Almost every theorem has the same form: **if** something holds, **then** something else holds. If a triangle has a right angle, then *a*² + *b*² = *c*². If *n* is even, then *n*² is even. And often the hypotheses come in pairs: if *x* = 2 **and** *y* = 3…

On the board, to prove an “if… then…” you start with “suppose that…”. To use one you already know, you check the condition and draw the conclusion. With “and”, you have to prove both parts, and if you know it, you know each part separately.

Lean does exactly this, with one tactic for each move.

## The question

How do you prove an “if *p*, then *q*” in Lean? How do you use one that's already proved? And how do you build an “and”, or take it apart?

## The idea

Each logical connective has two rules: one to **prove** it (when it's in the goal) and another to **use** it (when it's in a hypothesis).

| Connective | You write | To prove it (in the goal) | To use it (in a hypothesis `h`) |
|---|---|---|---|
| if *p*, then *q* | `p → q` | `intro hp`: you assume *p*, and the goal becomes *q* | `h hp`: with a proof of *p*, you get *q*. Or `apply h`: to prove *q*, *p* is enough |
| *p* and *q* | `p ∧ q` | `constructor`: two goals, *p* and *q*. Or `⟨hp, hq⟩` | `obtain ⟨hp, hq⟩ := h`: separates the two. Or `h.1` and `h.2` |

:::{important} Proving and using
When a proof gets stuck, the question is always the same: what form does the goal have, and what form do the hypotheses have? The form of the goal says which tactic **proves** it. The form of each hypothesis says which tactic **uses** it.
:::

## Building it

### 1 · Proving an “if… then…”

:::{tip} Predict
The goal is `∀ n : ℕ, n = 3 → n + 1 = 4`. What will appear in the panel after `intro n h`?
:::

```lean
import Mathlib

example : ∀ n : ℕ, n = 3 → n + 1 = 4 := by
  intro n h
  rw [h]

example (x : ℝ) : x > 2 → 2 * x > 4 := by
  intro hx
  linarith
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Suppose that…","etiqueta":"→ · intro","idea":"To prove “if *p*, then *q*”, you assume *p* and prove *q*. `intro` does both things: it puts *p* among the hypotheses and leaves *q* as the goal.","notas":{"1":"`intro n h` does two things: “let *n* be a natural number” and “suppose that *n* = 3”. The ∀ and the arrow disappear from the goal.","2":"With `h`, the rest is a rewrite.","3":"“Suppose that *x* > 2.” The arrow disappears and `hx : x > 2` moves to the hypotheses.","4":"`linarith` combines linear inequalities: from *x* > 2 it gets 2*x* > 4."}},"archivo":"datos/trazas/06-implication-1.json"}
```

- `p → q` reads “if *p*, then *q*”, or “*p* implies *q*”. You type the arrow as `\to` or `->`.
- `intro h` removes the first arrow from the goal and stores what came before it as the hypothesis `h`. It's the “suppose that…” you write on the board.
- `intro` is the same tactic you used with ∀ in Chapter 3. For Lean, “for every *n*” and “if *p*” work the same way: in both cases you take something and keep going.
- `intro n h` introduces two things in a row: the number and the hypothesis.
- `linarith` proves inequalities you can get by adding the hypotheses and multiplying them by numbers. It works in ℝ, in ℚ and in ℤ.

### 2 · Using an “if… then…”

You have an implication among the hypotheses. How do you use it?

```lean
import Mathlib

example (p q : Prop) (h : p → q) (hp : p) : q := by
  exact h hp

example (x : ℝ) (h : x > 2 → x ^ 2 > 4) (hx : x > 2) : x ^ 2 > 4 := by
  apply h
  exact hx
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"If the condition holds…","etiqueta":"→ · exact h hp · apply","idea":"There are two ways to use an implication `h : p → q`: forward, `h hp` is a proof of *q*; backward, `apply h` changes the goal *q* to *p*.","notas":{"1":"`h hp`: the implication applied to a proof of *p* gives a proof of *q*. Like a theorem applied to a specific case.","2":"Backward: “to prove *x*² > 4, it's enough to show that *x* > 2”. The goal changes to the condition of `h`.","3":"And the condition is in `hx`."}},"archivo":"datos/trazas/06-implication-2.json"}
```

- **Forward.** If `h : p → q` and `hp : p`, then `h hp` is a proof of `q`. You write it the way you apply a function to a number: `h` applied to `hp`.
- **Backward.** `apply h` looks at the conclusion of `h`. If it matches the goal, it changes the goal to the condition. It's the “it's enough to show that…” you write on the board.
- In mathematics this rule is called ***modus ponens***: from “if *p*, then *q*” and from *p*, you deduce *q*.

### 3 · Building an “and”, and taking it apart

```lean
import Mathlib

example (x y : ℕ) (hx : x = 2) (hy : y = 3) : x + y = 5 ∧ x * y = 6 := by
  constructor
  · rw [hx, hy]
  · rw [hx, hy]

example (x y : ℕ) (h : x = 2 ∧ y = 3) : x + y = 5 := by
  obtain ⟨hx, hy⟩ := h
  rw [hx, hy]

example (x y : ℕ) (h : x = 2 ∧ y = 3) : x + y = 5 := by
  rw [h.1, h.2]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"You build an “and” in parts, and you use it in parts","etiqueta":"∧ · constructor · obtain · .1 .2","idea":"To prove `p ∧ q`, you prove both. If you know `p ∧ q`, you know each one: `obtain` separates them into two hypotheses.","notas":{"1":"A goal with an “and” splits into two, as in Chapter 4.","4":"`obtain ⟨hx, hy⟩ := h` replaces the hypothesis `h` with its two halves, each with its own name.","6":"Without separating them: `h.1` is the first half of `h` and `h.2` is the second."}},"archivo":"datos/trazas/06-implication-3.json"}
```

- You type `∧` as `\and`. `p ∧ q` is true when both of them are.
- To prove it, `constructor` splits it into two goals, and you close each one separately.
- To use it, `obtain ⟨hx, hy⟩ := h` gets the two halves out as hypotheses with names. You type the angle brackets `⟨ ⟩` as `\<` and `\>`.
- `h.1` and `h.2` are the two halves without taking `h` apart. They're handy when you use each one only once.

### 4 · Putting the two pieces together

:::{tip} Predict
To prove `p ∧ q → q ∧ p`, which tactic goes first: the one for the arrow or the one for the “and”?
:::

```lean
import Mathlib

example (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

example (p q r : Prop) (h : p → q → r) (hp : p) (hq : q) : r := by
  exact h hp hq

example (p q r : Prop) : (p → q) → (q → r) → p → r := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"From the outside in","etiqueta":"intro · obtain · ⟨ , ⟩ · apply","idea":"The form of the goal is in charge. If it's an arrow, `intro`. If it's an “and”, you build it. And whatever reaches the hypotheses is used according to its form.","notas":{"1":"The goal is an arrow: `intro`. What comes before the arrow, `p ∧ q`, moves to the hypotheses.","2":"`h` is an “and”: it gets separated.","3":"`⟨hq, hp⟩` builds `q ∧ p` in one step, without `constructor`.","4":"`p → q → r` reads “if *p*, then, if *q*, then *r*”. With the two proofs, `h hp hq` gives *r*.","5":"Three arrows, three hypotheses. The goal `r` is left.","6":"To have `r`, `q` is enough…","7":"…and to have `q`, `p` is enough…","8":"…which is in `hp`."}},"archivo":"datos/trazas/06-implication-4.json"}
```

- The goal `p ∧ q → q ∧ p` is an arrow: the first thing is `intro`. The “and” in the hypotheses is separated next, and the one in the goal is built at the end. You work **from the outside in**.
- `⟨hq, hp⟩` builds an “and” in a single expression: first the proof of the left side, then the proof of the right side.
- `p → q → r` means `p → (q → r)`: the arrow groups to the right. That's why `h hp hq` works: `h hp` is a proof of `q → r`, and applied to `hq` it gives `r`.
- The last example is the **transitivity** of implication: if *p* implies *q* and *q* implies *r*, *p* implies *r*. With `apply` you reason backward, from the goal to what guarantees it.

::::{div}
:class: afondo
### 5 · An implication is a function

In Chapter 3 we saw that the type of a proof is what it proves. What about a proof of `p → q`?

```lean
import Mathlib

example (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩

theorem swap_and (p q : Prop) : p ∧ q → q ∧ p := by
  intro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

#check swap_and
#check (swap_and)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Proofs that transform proofs","etiqueta":"in depth · fun · →","idea":"A proof of `p → q` is a function: it takes a proof of *p* and returns one of *q*. The first example doesn't use tactics: it writes the function directly.","notas":{"1":"`intro` can also separate things on the way in: `⟨hp, hq⟩` does the `obtain` in the same step.","2":"And the “and” is built the other way around."}},"archivo":"datos/trazas/06-implication-5.json"}
```

The first example has no `by`: it's the proof written **directly**, without tactics. `fun h => ⟨h.2, h.1⟩` is a function, like `fun n => n * n` in Chapter 2. It takes a proof `h` of `p ∧ q` and returns a proof of `q ∧ p`, made from its halves in the opposite order.

This isn't a coincidence: in Lean, **a proof of `p → q` is a function** that turns proofs of *p* into proofs of *q*. The arrow in an implication and the arrow in functions, `ℕ → ℕ`, are the same arrow. That's why you write `h hp` the way you apply a function, and that's why `intro` works for both things.

`#check swap_and` gives its signature, `swap_and (p q : Prop) : p ∧ q → q ∧ p`. With parentheses, `#check (swap_and)` gives the full type: `∀ (p q : Prop), p ∧ q → q ∧ p`. The theorem is a function with three inputs: the two propositions, which come after the `∀`, and the proof of `p ∧ q`. It returns a proof of `q ∧ p`. This is the idea of **propositions as types**, which Part V develops.
::::

:::{admonition} The same idea in three languages
:class: seealso
“If *p* and *q*, then *q* and *p*” (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
theorem swap_and (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩
```

```coq
(* Rocq (Coq): intros, destruct, split *)
Theorem swap_and : forall p q : Prop, p /\ q -> q /\ p.
Proof.
  intros p q h.
  destruct h as [hp hq].
  split.
  - exact hq.
  - exact hp.
Qed.
```

```isabelle
(* Isabelle: one rule for each step *)
lemma "p & q --> q & p"
  apply (rule impI)
  apply (erule conjE)
  apply (rule conjI)
  apply assumption
  apply assumption
  done
```

All three take the same steps with different names: `intro` is `intros` in Rocq and `rule impI` in Isabelle; `obtain` is `destruct` and `erule conjE`; `constructor` is `split` and `rule conjI`. Isabelle names each rule of logic: `impI` is the one that *introduces* the implication, and `conjE` is the one that *eliminates* the conjunction. They're the same two rules as in this chapter's table, “prove” and “use”, which in logic are called **introduction** and **elimination**. After `erule conjE`, Isabelle shows the goal as `⟦p; q⟧ ⟹ q ∧ p`: the two halves already separated, as hypotheses.
:::

## Connections

- `intro` already appeared in Chapter 3 with ∀, and `constructor` appeared in Chapter 4. Now they have their place: they're the rules to **prove** the ∀, the arrow and the “and”.
- `obtain` appeared in the first proof in the book, in Chapter 0, to take apart “there exists *k* such that *n* = *k* + *k*”. Chapter 9 explains why it works the same way as with “and”.
- `exact h hp` is the same as `exact commutes 3 5` in Chapter 3: applying a result to specific cases.
- The arrow as a function comes back in Part V, in **propositions as types**.

## What is still missing

“And” asks for everything: both parts. What about “or”? To prove “*n* is even or *n* is odd”, one of the two is enough, but which one? And if you know that “*x* = 2 or *x* = −2”, you don't know which of the two it is: you have to reason in both cases. We'll see it in **Disjunction and cases**.

## Exercises

1. **A hypothesis you don't need.** With `hp : p`, prove `q → p`. Do you use what you introduce?

2. **Assuming and substituting.** Prove `x = 4 → x * 2 = 8`, with `x : ℕ`.

3. ***Modus ponens*.** With `h : x > 10 → x > 5` and `hx : x > 10`, prove `x > 5` on a single line.

4. **Separating.** With `h : a = 1 ∧ b = 2`, prove `b + a = 3`.

5. **Half an “and”.** Prove `p ∧ q → p`.

6. **On one line.** Prove `(p → q) → (q → r) → p → r` with a single `intro` and a single `exact`.

::::{div}
:class: afondo
7. **Two ways of saying the same thing.** Prove `(p → q → r) → (p ∧ q → r)`. What does it say in plain English?

8. **The simplest function.** What type does `#check fun (hp : p) => hp` give, with `p : Prop`? What theorem is it?
::::

## Answers

1. ```lean
   example (p q : Prop) (hp : p) : q → p := by
     intro _
     exact hp
   ```
   You don't use it: the hypothesis *q* isn't needed, and that's why you can give it the name `_`. What is true stays true with more hypotheses.
2. ```lean
   example (x : ℕ) : x = 4 → x * 2 = 8 := by
     intro h
     rw [h]
   ```
3. `exact h hx`.
4. ```lean
   example (a b : ℕ) (h : a = 1 ∧ b = 2) : b + a = 3 := by
     obtain ⟨ha, hb⟩ := h
     rw [ha, hb]
   ```
5. `intro h` and `exact h.1`.
6. ```lean
   example (p q r : Prop) : (p → q) → (q → r) → p → r := by
     intro hpq hqr hp
     exact hqr (hpq hp)
   ```
   `hpq hp` is a proof of *q*, and `hqr` applied to it gives *r*.

::::{div}
:class: afondo
7. ```lean
   example (p q r : Prop) : (p → q → r) → (p ∧ q → r) := by
     intro h ⟨hp, hq⟩
     exact h hp hq
   ```
   “If *p* implies that *q* implies *r*, then *p* and *q* together imply *r*”. Asking for two conditions one after the other is the same as asking for them at once.
8. `fun hp => hp : p → p`. It's the proof of “if *p*, then *p*”: the function that returns whatever it receives.
::::
