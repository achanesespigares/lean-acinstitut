---
title: "Rewriting: rw and simp"
subtitle: Swapping equals for equals, by hand or automatically
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

If *a* = *b* + 1 and *b* = 2*c*, what is *a*? On the board, nobody hesitates: you substitute 2*c* for *b* and you get *a* = 2*c* + 1. Swapping one thing for another that's equal to it is the most common step in mathematics, so common that you hardly notice it.

In the previous chapter, `rw` did exactly that twice. Now it's time to look at how it does it: what it looks for, what it changes and what it does when it finds nothing. And to meet `simp`, which makes many substitutions in a row without you asking for them one by one.

## The question

If you have an equality, how do you use it to change the goal? Can you use it the other way around, or inside a hypothesis? And what does `simp` do when you don't tell it what to use?

## The idea

- `rw [h]`, with `h : A = B`, looks for `A` in the goal and changes it to `B`. Always from left to right.
- `rw [← h]` uses it the other way around: it looks for `B` and changes it to `A`.
- `rw [h] at h₂` rewrites in the hypothesis `h₂`, not in the goal.
- The equality can be a hypothesis or a theorem that's already proved: `mul_comm`, `add_zero`, `two_mul`…
- When it's done, `rw` tries a quick version of `rfl`. If the two sides of the goal are the same, or a calculation with specific natural numbers makes them the same, the goal closes by itself.
- `simp` rewrites with a list of equalities that Mathlib has marked as simplifications, over and over again, until it can't go any further.

:::{important} rw doesn't reason: it searches and replaces
`rw` doesn't know any mathematics. It looks for the left side of the equality, letter by letter, and changes it to the right side. If it doesn't find it exactly as is, it fails, even if the goal is obviously true.
:::

## Building it

### 1 · Substituting step by step

:::{tip} Predict
With `h1 : a = b + 1`, what goal does `rw [h1]` leave in `a = 2 * c + 1`?
:::

```lean
import Mathlib

example (a b c : ℕ) (h1 : a = b + 1) (h2 : b = 2 * c) : a = 2 * c + 1 := by
  rw [h1]
  rw [h2]

example (a b : ℕ) (h : a = b) (hb : b = 5) : a + a = 10 := by
  rw [← h] at hb
  rw [hb]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Swapping equals for equals","etiqueta":"rw · ← · at","idea":"`rw [h]` changes the left side of `h` to the right side. With `←`, the other way around. With `at`, in a hypothesis instead of in the goal.","notas":{"1":"`a` becomes `b + 1`. The hypotheses don't change.","2":"`b` becomes `2 * c`. That would leave `2 * c + 1 = 2 * c + 1`, and the `rfl` that `rw` tries at the end closes it.","3":"`← h` uses `a = b` the other way around: it looks for `b` and puts `a` in its place. And `at hb` does it in the hypothesis `hb`, which becomes `a = 5`.","4":"Now it works: `a` to `5`, and `5 + 5 = 10` is closed by calculating."}},"archivo":"datos/trazas/05-rewriting-1.json"}
```

- `rw [h1]` changes **every** `a` in the goal to `b + 1`. Here there's only one.
- After `rw [h2]`, the goal would be `2 * c + 1 = 2 * c + 1`. `rw` tries `rfl` and closes it: that's why you don't need anything else.
- In the second example, `hb` gives the value of `b`, but the goal only has `a`. `rw [hb]` wouldn't find anything. That's why you change `hb` first: `rw [← h] at hb` looks for `b` in `hb` and puts `a` in its place.
- There are two ways to do the same thing: change the goal until it fits what you know, or change what you know until it fits the goal.

### 2 · Rewriting with theorems

A hypothesis can be an equality. So can a theorem from Mathlib, except that the theorem holds for all numbers. `mul_comm` says that *a* · *b* = *b* · *a*; `two_mul` says that 2 · *a* = *a* + *a*; and `add_zero` says that *a* + 0 = *a*.

```lean
import Mathlib

example (x y : ℕ) : x * y + y * x = 2 * (x * y) := by
  rw [mul_comm y x]
  rw [two_mul]

example (a b : ℕ) : a + b + 0 = b + a := by
  rw [add_zero, add_comm]

example (x : ℕ) (h : x + 0 = 7) : x = 7 := by
  rw [add_zero] at h
  exact h
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A theorem is just another equality","etiqueta":"mul_comm · two_mul · add_zero","idea":"You use Mathlib's theorems the same way as hypotheses. You can put several inside the brackets, and they're applied in order.","notas":{"1":"`mul_comm y x` is the equality `y * x = x * y`: it changes `y * x` to `x * y`.","2":"`two_mul` says that `2 * a = a + a`. Here, with `a = x * y`, the goal becomes `x * y + x * y = x * y + x * y`, and it's closed.","3":"Two rewrites on one line: first `add_zero` removes the `+ 0`, then `add_comm` flips `a + b`.","4":"`add_zero` in the hypothesis: `x + 0 = 7` becomes `x = 7`.","5":"`exact h`: the hypothesis is exactly the goal."}},"archivo":"datos/trazas/05-rewriting-2.json"}
```

- `mul_comm y x` is the theorem `mul_comm` with the numbers you choose: `y * x = x * y`. With the arguments, you know which product gets changed.
- With `rw [two_mul]`, Lean looks for something of the form `2 * _` and finds it in `2 * (x * y)`. The blank gets filled in by itself.
- `rw [add_zero, add_comm]` does two rewrites in a row, on a single line. It's the same as writing two `rw`s.
- The theorems have names you can read: `add` is addition, `mul` is multiplication, `zero` is the number zero, `comm` is the commutative property. `two_mul` is “two times”.

### 3 · When `rw` finds nothing

:::{tip} Predict
`h : a = 3` and the goal is `b + 1 = 4`. What will `rw [h]` do?
:::

```lean
import Mathlib

example (a b : ℕ) (h : a = 3) : b + 1 = 4 := by
  rw [h]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Looking for something that isn't there","etiqueta":"rw · error","espera_error":true,"idea":"`rw [h]` looks for the left side of `h`, `a`, in the goal. There is no `a`, so it can't do anything and Lean gives an error.","notas":{"1":"Lean says it didn't find `a` in `b + 1 = 4`, and shows the panel just as it was."}},"archivo":"datos/trazas/05-rewriting-3.json"}
```

- The error says *did not find an occurrence of the pattern a*: it couldn't find the pattern `a` in the goal.
- Below it, Lean copies the panel: that way you see what it was looking for and where.
- This error is one of the most common. It almost always means one of three things: the equality goes the other way around (you need `←`), what you're looking for is in a hypothesis (you need `at`), or the expression is written differently (`x * 2` isn't the same as `2 * x`).

### 4 · `simp`: many rewrites at once

`rw` does what you tell it. `simp` decides for itself: it has a list of thousands of simple equalities, such as `x + 0 = x`, `x * 1 = x` or `0 + x = x`, and it applies them for as long as it can.

```lean
import Mathlib

example (x : ℕ) (h : 0 + x * 1 = 7) : x + 0 = 7 := by
  simp at h
  simp
  exact h

example (x y : ℕ) (h : x = y) : x + 0 = y * 1 := by
  simp [h]

example (x : ℕ) : 0 + x * 1 = x := by
  simp?
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Simplifying without saying how","etiqueta":"simp · simp at · simp [h] · simp?","idea":"`simp` simplifies with everything it knows. `simp at h` does it in a hypothesis, `simp [h]` adds `h` to its list and `simp?` says what it used.","notas":{"1":"`0 + x * 1` becomes just `x`: the hypothesis is now `x = 7`.","2":"`x + 0` becomes `x`. The goal doesn't close by itself, but it now matches `h`.","3":"And `exact h` finishes it off.","4":"With `[h]`, `simp` also changes `x` to `y`. That leaves `y = y`, and it's closed.","5":"`simp?` does the same as `simp` and also writes in Lean messages which theorems it used."}},"archivo":"datos/trazas/05-rewriting-4.json"}
```

- `simp at h` simplifies the hypothesis: `0 + x * 1 = 7` becomes `x = 7`.
- `simp` simplifies the goal, `x + 0 = 7`, down to `x = 7`. It doesn't close it, because it doesn't know that `x` is 7: that's in `h`, and `simp` doesn't look at the hypotheses unless you give them to it.
- `simp [h]` adds `h` to its list of equalities. In the second example it changes `x` to `y` and removes the `+ 0` and the `* 1`, which leaves `y = y`, and that closes the goal.
- `simp?` answers, in Lean messages, `simp only [mul_one, zero_add]`: the two theorems it used. You can copy that line into your proof. `simp only […]` uses only the theorems on the list: it takes longer to write, but it doesn't change if Mathlib adds new simplifications.

::::{div}
:class: afondo
### 5 · What exactly `rw` changes

In section 2 we wrote `mul_comm y x`. What if you write just `mul_comm`, without saying which product?

```lean
import Mathlib

example (x y : ℕ) : x * y + y * x = 2 * (x * y) := by
  rw [mul_comm]
  rw [two_mul]

example (x y : ℕ) : x * y + y * x = 2 * (x * y) := by
  nth_rewrite 2 [mul_comm]
  rw [two_mul]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The first match decides","etiqueta":"in depth · rw · nth_rewrite","idea":"Without arguments, `rw [mul_comm]` looks for the first product in the goal, settles on it and changes every place where it appears. `nth_rewrite 2` changes only the second one.","notas":{"1":"The first product it finds is `x * y`. It changes it to `y * x` in the two places where it appears; the `y * x` that was already there isn't touched.","2":"Now everything is written with `y * x`, and `two_mul` closes it just the same.","3":"`nth_rewrite 2` changes only the second product in the goal, `y * x`.","4":"And it closes just the same."}},"archivo":"datos/trazas/05-rewriting-5.json"}
```

`mul_comm` without arguments has two blanks: it says that `?a * ?b = ?b * ?a` for any `?a` and `?b`. `rw` goes through the goal, takes the **first** product that fits, here `x * y`, and fills in the blanks: `?a = x` and `?b = y`. Then it changes **every** occurrence of `x * y`, but not those of `y * x`, which is a different expression.

The result, `y * x + y * x = 2 * (y * x)`, isn't what we did in section 2, but it works too. With `nth_rewrite 2 [mul_comm]` you choose by hand: it changes only the second match.

That's why, in long proofs, it's a good idea to give the arguments (`mul_comm y x`): the proof says exactly what changes, and it doesn't break if the order of the goal changes.

`simp` has the opposite problem: with `add_comm` it could go around in circles forever (`a + b` → `b + a` → `a + b`…). It doesn't, because with commutative properties it only changes the order if the result is “more ordered” according to an internal rule. That's why `simp [add_comm]` proves `a + b = b + a` and doesn't get stuck.
::::

:::{admonition} The same idea in three languages
:class: seealso
If *a* = *b* + 1 and *b* = 2*c*, then *a* = 2*c* + 1 (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: rw closes the goal by itself with rfl at the end
example (a b c : ℕ) (h1 : a = b + 1) (h2 : b = 2 * c) : a = 2 * c + 1 := by
  rw [h1, h2]
```

```coq
(* Rocq (Coq): rewrite doesn't close the goal; you need reflexivity *)
Goal forall a b c : nat, a = b + 1 -> b = 2 * c -> a = 2 * c + 1.
Proof.
  intros a b c h1 h2.
  rewrite h1. rewrite h2.
  reflexivity.
Qed.
```

```isabelle
(* Isabelle: simp only with the two equalities *)
lemma
  assumes h1: "a = b + 1" and h2: "b = 2 * c"
  shows "a = 2 * c + (1::nat)"
  by (simp only: h1 h2)
```

In Rocq, `rewrite` works just like `rw`, also with `<-` to go the other way and with `in hb` instead of `at hb`. But it doesn't close the goal: after the two `rewrite`s you're left with `2 * c + 1 = 2 * c + 1`, and you have to write `reflexivity`. In Isabelle, the closest thing to `rw` is `subst`, which makes one rewrite at a time. Here we use `simp`, which rewrites with the equalities you give it, from left to right, and `simp only` uses just those.
:::

## Connections

- In Chapter 3, `simp` proved `0 + n = n`, which `rfl` couldn't. Now you know why: `simp` uses the theorem `zero_add`.
- `rw [hk]` appeared in the first proof in the book, in Chapter 0, to change `n` to `k + k`.
- `rw` will come back in almost every chapter about mathematics, and `←` and `at` will come back when the proofs get longer, as in the RSA project. In Part II, with equality and `calc`, many rewrites will be chained together in a single calculation.
- In Part V, the chapter “What `simp`, `omega` and `decide` do” opens up `simp`: how it chooses and in what order.

## What is still missing

So far, the goals have been equalities and “ands”. But mathematics is full of “if… then…”: if *n* is even, then *n*² is even. What does Lean do with an implication? How do you assume something, and how do you use a hypothesis that is itself an “if… then”? Part II starts, with **Implication and conjunction**.

## Exercises

1. **Predict and check.** With `h : x = 5`, is `rw [h]` enough to prove `x + x = 10`? Why?

2. **Two substitutions.** With `h1 : x = 2` and `h2 : y = x + 1`, prove `y * x = 6` with a single `rw`. Does the order of `h2` and `h1` inside the brackets matter?

3. **In the hypothesis.** With `h : a + 0 = b`, prove `b = a` using `rw … at h`.

4. **From both sides.** With `h : p = q` and `hq : q = 4`, prove `p * 2 = 8` in two ways: rewriting only the goal, and rewriting `hq` first.

5. **The error.** Why does `rw [h]` fail with `h : a = 3` and the goal `b + 1 = 4`? Is there any change to `h` that fixes it?

6. **What did it use?** What does `simp?` answer for the goal `(x + 0) * 1 = x`?

::::{div}
:class: afondo
7. **The first match.** In the goal `x * y + y * x = 2 * (x * y)`, what goal does `rw [mul_comm]` leave? What about `nth_rewrite 2 [mul_comm]`?

8. **Without automatic closing.** In Rocq, what is left after `rewrite h1. rewrite h2.` in the example in the box? And in Lean after `rw [h1, h2]`?
::::

## Answers

1. Yes. `rw [h]` changes both `x`s to `5`, the goal becomes `5 + 5 = 10` and the `rfl` that `rw` tries at the end closes it.
2. `rw [h2, h1]`. The order does matter: first `h2` changes `y` to `x + 1` and the goal becomes `(x + 1) * x = 6`; then `h1` changes both `x`s to `2`, and `(2 + 1) * 2 = 6` is closed. With `rw [h1, h2]` it doesn't work: `h1` changes the `x` in the goal to `2`, which leaves `y * 2 = 6`; then `h2` changes `y` to `x + 1` and brings an `x` back in. Lean is left with `(x + 1) * 2 = 6` and says *unsolved goals*: there's still a goal to close.
3. ```lean
   example (a b : ℕ) (h : a + 0 = b) : b = a := by
     rw [add_zero] at h
     rw [h]
   ```
   After the first step, `h : a = b`. After the second, the goal is `b = b`. You can also use `simp at h` instead of `rw [add_zero] at h`.
4. Only the goal: `rw [h, hq]`. First `hq`: `rw [← h] at hq` leaves `hq : p = 4`, and `rw [hq]` finishes it off.
5. `rw [h]` looks for `a` in the goal, and the goal has no `a`. No change to `h` fixes it: the goal says nothing about `a`, and `b + 1 = 4` can't be proved without knowing the value of `b`.
6. `simp only [add_zero, mul_one]`.

::::{div}
:class: afondo
7. `rw [mul_comm]` settles on the first product, `x * y`, and changes it everywhere it appears: `y * x + y * x = 2 * (y * x)`. `nth_rewrite 2 [mul_comm]` changes only the second product, `y * x`: `x * y + x * y = 2 * (x * y)`.
8. In Rocq you're left with the goal `2 * c + 1 = 2 * c + 1`, and you have to close it with `reflexivity`. In Lean, `rw` tries `rfl` at the end, and the goal is closed without writing anything else.
::::
