---
title: The goals panel
subtitle: What Lean knows, what's missing and how to move between the two
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

In a proof by hand there are two things in view all the time, even if you don't write them down: what you already know (the data, the hypotheses, what you've deduced) and what you still have to prove.

Lean always writes them down. After each tactic, the **goals panel** says what you have and what you're missing. In the earlier chapters we only looked at it in passing. In this one we read it slowly, because it's the tool you'll work with for the rest of the book.

## The question

What does each line of the panel mean? What happens when you have to prove two things at once? And how do you tell Lean “I'm working on this one now”?

## The idea

The panel has two parts, separated by the symbol `⊢`:

```text
x y : ℕ           ← two natural numbers: they're grouped if they have the same type
hx : x = 3        ← a hypothesis: its name and what it states
hy : y = 2 * x
⊢ y = 6           ← the goal: what's left to prove
```

- **Above** `⊢` is the **context**: the variables and hypotheses you can use. Each line is `name : type`. For a number, the type says what kind of number it is. For a hypothesis, the type is what it states.
- **After** `⊢` is the **goal**, what's left to prove.
- Each tactic changes the panel: it adds hypotheses, changes the goal, splits it into several or closes it. When there are no goals left, the proof is done.

:::{important} Several goals, one at a time
Sometimes you have to prove several things: for example, the two halves of an “and”. Then the panel has several goals, each with its own context. Lean always works on the **first** one. With the dot `·` you tell it “now, just this one”, and you can't leave the dot until you close that goal.
:::

## Building it

### 1 · Reading the panel

:::{tip} Predict
If you replace `y` in the goal `y = 6` with what `hy` says, what goal is left?
:::

```lean
import Mathlib

example (x y : ℕ) (hx : x = 3) (hy : y = 2 * x) : y = 6 := by
  rw [hy]
  rw [hx]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"What you know and what you're missing","etiqueta":"context · ⊢ · goal","idea":"Before the first tactic, the panel copies the statement: the data and the hypotheses go above `⊢`, and what has to be proved goes after it.","notas":{"0":"`x y : ℕ`: two natural numbers. `hx` and `hy`: two hypotheses, with what they state. After `⊢`, the goal.","1":"`rw [hy]` changes `y` to `2 * x` in the goal. The context doesn't change.","2":"Now `rw [hx]` changes `x` to `3`: that leaves `2 * 3 = 6`, which Lean checks by calculating. There are no goals left."}},"archivo":"datos/trazas/04-goals-panel-1.json"}
```

- Before the first tactic, the panel is the statement written vertically. The data `(x y : ℕ)` and the hypotheses `(hx : x = 3)` and `(hy : y = 2 * x)` move above the line. What comes after the last colon, `y = 6`, is the goal.
- `x y : ℕ` takes up a single line: Lean groups consecutive variables of the same type.
- `rw [hy]` (short for *rewrite*) changes the left side of `hy` to the right side in the goal. The next chapter explains it in detail.
- After `rw [hx]`, the goal would be `2 * 3 = 6`. After rewriting, `rw` tries `rfl`, which closes the goal by calculating.

### 2 · Several goals at once

To prove “*A* and *B*” you have to prove *A* and, separately, *B*. The tactic `constructor` splits the goal into those two.

:::{tip} Predict
The goal is `n > 3 ∧ n < 5 ∧ n ≠ 0`, with three parts. How many goals does `constructor` split it into?
:::

```lean
import Mathlib

example (n : ℕ) (h : n = 4) : n > 3 ∧ n < 5 ∧ n ≠ 0 := by
  constructor
  · omega
  · constructor
    · omega
    · omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Splitting the goal and closing it piece by piece","etiqueta":"constructor · ·","idea":"`constructor` splits an “and” into two goals. Each dot `·` works on a single goal and doesn't end until it's closed; the others keep waiting.","notas":{"1":"Two goals, not three: `∧` groups to the right, so the goal was `n > 3 ∧ (n < 5 ∧ n ≠ 0)`. Each one has its name: `left` and `right`.","2":"Inside the first dot, Lean only sees the goal `left`, and `omega` closes it using `h`.","3":"Inside the second dot, another “and”: another `constructor`. The names chain together: `right.left` and `right.right`.","4":"`right.left` is closed. Only `right.right` is still open.","5":"And the last one."}},"archivo":"datos/trazas/04-goals-panel-2.json"}
```

- `constructor` gives **two** goals: `∧` groups to the right, and the goal was `n > 3 ∧ (n < 5 ∧ n ≠ 0)`. The first one is `n > 3` and the second is the rest.
- Each goal has its context, here the same for both, and a name, `case left` and `case right`. The names chain together: splitting `right` gives `right.left` and `right.right`.
- The dot `·` encloses the work on one goal. Lean shows only that one, and gives an error if the dot ends without closing it. The indentation shows where each dot ends, as in a list.
- `omega` solves equalities and inequalities with sums of naturals and integers, using the hypotheses in the context. Here `h : n = 4` is enough.

### 3 · Choosing the goal by its name

The dot works on the first goal. With `case` you choose which one, by its name.

```lean
import Mathlib

example (n : ℕ) (h : n = 4) : n > 3 ∧ n < 5 := by
  constructor
  case left => omega
  case right => omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"case: the goal by its name","etiqueta":"case · =>","idea":"`case left =>` looks for the goal called `left` and applies what comes after `=>` only to it.","notas":{"1":"Two goals: `left` and `right`.","2":"`case left =>` picked the goal `left`. What comes after the arrow, `omega`, works only on it.","3":"And now the goal `right`."}},"archivo":"datos/trazas/04-goals-panel-3.json"}
```

- `case left => omega` does the same as `· omega`, but it says which goal it means. If none of them is called `left`, Lean gives an error.
- With `case` you can work on the goals in any order: `case right` first and `case left` afterward is fine too.
- `case` makes long proofs easier to read: it says which part is being proved, so you don't have to count goals.

### 4 · Adding what you know: `have` and `show`

On the board, halfway through a proof, you write “first we prove that *a* = 7”. In Lean, that's `have`.

```lean
import Mathlib

example (a : ℕ) (h : a + 3 = 10) : a * 2 = 14 := by
  have ha : a = 7 := by omega
  rw [ha]

example (a : ℕ) (h : a + 3 = 10) : a * 2 = 14 := by
  show a * 2 = 14
  omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"An intermediate result","etiqueta":"have · show","idea":"`have` proves something on the side and adds it to the context with a name. `show` writes the goal you think you have: if it doesn't match, Lean complains.","notas":{"1":"`have ha : a = 7 := by omega`: a new line in the context, `ha : a = 7`. The goal doesn't change.","2":"Internally, `have` opens a goal of its own, `a = 7`, and `omega` closes it with `h`.","3":"With `ha`, the goal `a * 2 = 14` becomes `7 * 2 = 14`, and it's closed by calculating.","4":"`show a * 2 = 14` doesn't change anything: it confirms that this is the goal. It's a reminder for whoever is reading.","5":"`omega` on its own gets there too, without the intermediate step."}},"archivo":"datos/trazas/04-goals-panel-4.json"}
```

- `have ha : a = 7 := by omega` has three parts: the name, `ha`; what it states, `a = 7`; and its proof, after `:=`. When it's done, `ha` is in the context.
- The proof of a `have` is a separate goal, with the same context. The viewer shows it in its own step.
- `show` writes the goal you expect. If that isn't the goal, Lean gives an error. It helps you read the proof without the panel in front of you, and check that you are where you think you are.
- `show` also accepts a goal that is equal **by definition**: with the goal `2 + 2 = 4`, `show 4 = 4` works, because Lean calculates `2 + 2`.

::::{div}
:class: afondo
### 5 · Names you can't type

If you use `intro` without giving a name, what does Lean call the number?

```lean
import Mathlib

example : ∀ n : ℕ, n + 0 = n := by
  intro
  rfl

example : ∀ n : ℕ, n + 0 = n := by
  intro
  rename_i m
  rfl
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The name with a dagger","etiqueta":"in depth · intro · rename_i","idea":"Without a name, `intro` leaves a variable with a dagger after it, `n✝`. You see it in the panel, but you can't type it in a tactic. `rename_i` gives it a name.","notas":{"1":"`n✝`: Lean keeps the name from the statement and adds the dagger. You can't refer to that variable.","2":"`rfl` doesn't need to name it.","3":"`n✝` again…","4":"…and `rename_i m` gives it a name you can use: `m`.","5":"Same as before."}},"archivo":"datos/trazas/04-goals-panel-5.json"}
```

Without a name, `intro` leaves `n✝ : ℕ` in the context. The dagger (✝) marks an **inaccessible** name: Lean shows it in the panel, but you can't type it in a tactic. `n✝` isn't a valid name in the code, so there's no way to refer to it, whether in `rw [n✝]` or in `omega`.

It happens because `intro` without a name creates the variable on its own. Lean reuses the name from the statement, `n`, so you recognize it, and marks it so it doesn't clash with any `n` that you write.

`rename_i m` gives a name to the last inaccessible variable. In practice it's better to write `intro n` from the start: the proof is easier to read and there's nothing to rename.
::::

:::{admonition} The same idea in three languages
:class: seealso
Splitting “*n* > 3 and *n* < 5” into two goals, knowing that *n* = 4 (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026). All three show the panel in a similar way:

```text
-- Lean, after constructor
case left                case right
n : ℕ                    n : ℕ
h : n = 4                h : n = 4
⊢ n > 3                  ⊢ n < 5
```

```coq
(* Rocq (Coq): split splits the goal; Show displays the panel *)
Require Import Arith Lia.
Goal forall n : nat, n = 4 -> n > 3 /\ n < 5.
Proof.
  intros n h. split.
  - lia.
  - lia.
Qed.
```

```text
(* Rocq, after split *)
2 goals

  n : nat
  h : n = 4
  ============================
  n > 3

goal 2 is:
 n < 5
```

```isabelle
(* Isabelle: the rule conjI splits the “and” *)
lemma "(n::nat) = 4 ==> n > 3 & n < 5"
  apply (rule conjI)
  apply simp
  apply simp
  done
```

```text
(* Isabelle, after rule conjI *)
goal (2 subgoals):
 1. n = 4 ⟹ 3 < n
 2. n = 4 ⟹ n < 5
```

Rocq uses a line of equals signs where Lean puts `⊢`, and for the second goal it only shows what's missing. Isabelle doesn't keep the context separate: each subgoal carries its hypotheses in front, joined with `⟹`. And it writes `3 < n` where Lean writes `n > 3`: for Isabelle, `>` is just another way of writing `<`.
:::

## Connections

- In Chapter 3, `intro n` added `n : ℕ` to the context and removed the ∀ from the goal. Now you know how to read that: one more line above `⊢`.
- `constructor` and the dot `·` come back in Part II, with conjunction and disjunction. Each logical rule says how the panel changes.
- `have` is how you write long proofs step by step. We'll use it in almost every chapter about mathematics.
- `rw` has shown up twice. The next chapter explains what it looks for and what it changes.

## What is still missing

`rw [hy]` changed `y` to `2 * x`, and `rw [hx]` closed the goal without asking for anything else. Why did it close it? What happens if what you want to change isn't in the goal, or is the other way around? And what does `simp` do, which in Chapter 3 proved `0 + n = n` without being told how? We'll see it in the next chapter, **Rewriting: rw and simp**.

## Exercises

1. **Reading a panel.** In this panel, how many variables are there, how many hypotheses, and what is the goal?

   ```text
   a b : ℕ
   h : a < b
   ⊢ a ≤ b
   ```

2. **Counting goals.** With `p q r : Prop`, how many goals does `constructor` leave for `p ∧ q ∧ r`? What are they called?

3. **Two goals.** Prove, with `constructor` and two dots, that if *n* = 2 then *n* + *n* = 4 and *n* · *n* = 4.

4. **An intermediate step.** Knowing that 2*a* = 10, prove that *a* + 1 = 6 with a `have` that gives the value of *a*.

5. **The other way around.** Do Exercise 3 again with `case`, proving the second goal first.

6. **What you think is missing.** In `example (x : ℕ) (h : x + 1 = 5) : x = 4`, write `show` with the goal before closing it with `omega`. What happens if you write `show x = 5`?

::::{div}
:class: afondo
7. **The dagger.** Prove `∀ x : ℕ, x * 0 = 0` starting with `intro`, without a name. What does the panel show? Give it a name and finish.

8. **Hypotheses in every subgoal.** In Isabelle, after `rule conjI`, the hypothesis `n = 4` appears twice. Why? Where is it in Lean?
::::

## Answers

1. Two variables, `a` and `b`, both natural and on the same line. One hypothesis, `h : a < b`. The goal is `a ≤ b`.
2. Two: `case left`, with goal `p`, and `case right`, with goal `q ∧ r`. `∧` groups to the right.
3. ```lean
   example (n : ℕ) (h : n = 2) : n + n = 4 ∧ n * n = 4 := by
     constructor
     · rw [h]
     · rw [h]
   ```
   After `rw [h]`, the goals are `2 + 2 = 4` and `2 * 2 = 4`, and the `rfl` that `rw` tries at the end closes them.
4. ```lean
   example (a : ℕ) (h : 2 * a = 10) : a + 1 = 6 := by
     have ha : a = 5 := by omega
     rw [ha]
   ```
5. ```lean
   example (n : ℕ) (h : n = 2) : n + n = 4 ∧ n * n = 4 := by
     constructor
     case right => rw [h]
     case left => rw [h]
   ```
6. `show x = 4` and then `omega`. With `show x = 5`, Lean gives an error: that isn't the goal, and it isn't equal to it by definition either.

::::{div}
:class: afondo
7. After `intro`, the panel shows `x✝ : ℕ ⊢ x✝ * 0 = 0`. With `rename_i y` it becomes `y : ℕ ⊢ y * 0 = 0`, and `rfl` closes it: the product of natural numbers is defined by looking at the second factor, and *y* · 0 = 0 is one of its rules.
   ```lean
   example : ∀ x : ℕ, x * 0 = 0 := by
     intro
     rename_i y
     rfl
   ```
8. Isabelle has no shared context: each subgoal is a complete statement, “if *n* = 4, then…”, so each one carries the hypothesis in front. In Lean, `h : n = 4` is in the context of each goal, above `⊢`.
::::
