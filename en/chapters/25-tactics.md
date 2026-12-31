---
title: Your own tactics
subtitle: Tactics are programs in Lean, and you can write your own
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Chapter 24 made it clear who does what: the kernel checks, the tactics build. And tactics aren't part of the kernel: they're **programs written in Lean**. `omega`, `simp`, `linarith`, `get_elem_tactic`… they're all written in the same language we use for proving.

Throughout the book, some sequences keep coming back: “try `omega`, and if that fails, `linarith`”; “give this witness and do the calculation”. In class, when an argument keeps coming back, you give it a name (“by the earlier lemma…”). In Lean you can do the same with tactics.

## The question

How do you define a new tactic? Can it take arguments? Can you extend it later, like `get_elem_tactic`? And can you write one that really looks inside the goal?

## The idea

There are three levels, from least to most powerful:

| Tool | What it does | Example |
|---|---|---|
| `macro` | gives a name to a combination of tactics that already exist | `macro "linear" : tactic => `(tactic| first \| omega \| linarith)` |
| `syntax` + `macro_rules` | declares a tactic and gives it several ways of acting, which you can extend later | `my_auto`, with one rule for `omega` and another for `positivity` |
| `elab` | a program that reads the goal and the hypotheses and builds the proof by hand | `my_assumption`: looks for a hypothesis that matches the goal |

And to combine tactics, a few pieces: `first | t₁ | t₂` (the first one that works), `t₁ <;> t₂` (*t₂* on every goal that *t₁* leaves), `all_goals t` (on every open goal), `try t` (if it fails, no harm done) and `repeat' t` (for as long as it works).

:::{important} A new tactic adds no risk
A tactic of yours, however badly written, can only **build a term**. The kernel checks it just like all the others. If the tactic gets it wrong, the result is an error, never a false theorem. That's why anyone can write tactics without endangering what Lean proves: it's the advantage of the de Bruijn criterion of Chapter 24.
:::

## Building it

### 1 · A tactic with a name

:::{tip} Predict
`linear` tries `omega` and, if it fails, `linarith`. Will it be able to prove 0 ≤ *x*² with *x* real?
:::

```lean
import Mathlib

macro "linear" : tactic => `(tactic| first | omega | linarith)

example (x y : ℕ) (h : x + y ≤ 10) : x ≤ 10 := by
  linear

example (a b : ℝ) (h : a < b) : a ≤ b + 1 := by
  linear

example (x : ℝ) : 0 ≤ x ^ 2 := by
  linear
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Giving a combination a name","etiqueta":"macro · first","espera_error":true,"idea":"`macro` defines a new word that Lean replaces with the tactics you choose. `linear` is `first | omega | linarith`: it tries the first one and, if that fails, the second.","notas":{"1":"Natural numbers: `omega` works, the first on the list.","2":"Real numbers: `omega` knows nothing about reals and fails; `first` moves on to `linarith`, which can do it.","3":"*x*² isn't linear: both fail. The error you see is the one from the last, `linarith`."}},"archivo":"datos/trazas/25-tactics-1.json"}
```

- `macro "linear" : tactic => …` says three things: the name (`"linear"`), what kind of thing it is (a tactic) and what it gets replaced with. What goes inside `` `(tactic| …) `` is ordinary tactic code.
- `first | omega | linarith` tries the alternatives in order and keeps the first one that works. If they all fail, it shows the error from the last one.
- The third example is useful precisely because it fails: `linear` can only do what `omega` and `linarith` do. For 0 ≤ *x*² you'd need `positivity` (exercise 4).

### 2 · Combining tactics

```lean
import Mathlib

example (n : ℕ) : n ≤ n + 1 ∧ n < n + 2 := by
  constructor <;> omega

example (a b : ℕ) (ha : a = 2) (hb : b = 3) : a + b = 5 ∧ a * b = 6 ∧ b - a = 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals subst ha hb
  all_goals rfl

example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  repeat' constructor
  all_goals assumption
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"One tactic for many goals","etiqueta":"<;> · all_goals · repeat'","idea":"When a tactic leaves several similar goals, you don't need to deal with them one by one: `<;>` and `all_goals` apply the same tactic to all of them, and `repeat'` repeats a tactic for as long as it keeps working.","notas":{"1":"`constructor` leaves two goals, and `<;> omega` closes both.","2":"`refine` leaves three holes, one for each part of the “and”.","3":"In all three goals, *a* and *b* are replaced with their values…","4":"…and all three are calculations that you close with `rfl`.","5":"`repeat'` applies `constructor` while it can, also to the goals that come up along the way: that leaves *p*, *q* and *r* separately.","6":"And each one is among the hypotheses."}},"archivo":"datos/trazas/25-tactics-2.json"}
```

- `t₁ <;> t₂` applies *t₂* to **every** goal that *t₁* leaves. It's the most compact way when a tactic splits the goal into pieces that are all solved alike.
- `all_goals t` does the same, but on every goal that's open at that moment, wherever it comes from.
- `repeat'` repeats a tactic for as long as it works, on the new goals too. Plain `repeat` isn't enough here: it stops as soon as it fails on the first goal (*p*, which can't be split), and leaves *q* ∧ *r* untouched.

### 3 · A tactic with arguments

A tactic can take whatever you write after it: a term, a name, a number.

```lean
import Mathlib

macro "use_and_compute " t:term : tactic => `(tactic| (refine ⟨$t, ?_⟩; norm_num))

example : ∃ n : ℕ, n * n = 49 := by
  use_and_compute 7

example : ∃ x : ℝ, 2 * x + 1 = 8 := by
  use_and_compute 7 / 2
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A tactic that takes a witness","etiqueta":"macro · arguments · $t","idea":"`t:term` says that, after the name, the tactic expects a term. Inside, `$t` is that term: `use_and_compute 7` becomes `refine ⟨7, ?_⟩; norm_num`.","notas":{"1":"The witness is 7, and `norm_num` checks 7 · 7 = 49.","2":"With real numbers: the witness is 7/2, and `norm_num` checks 2 · (7/2) + 1 = 8."}},"archivo":"datos/trazas/25-tactics-3.json"}
```

- `t:term` declares the argument: a Lean term, which inside the definition is written `$t`. It's like the parameter of a function, but for code.
- `refine ⟨$t, ?_⟩` gives the witness of the “there exists” and leaves a hole for the property; `norm_num` fills it by doing the calculation. It's the pair `use` + `norm_num` from many chapters, with a name.
- Lean replaces the macro **before** running anything: to Lean, `use_and_compute 7` and `refine ⟨7, ?_⟩; norm_num` are exactly the same thing.

### 4 · A tactic you can extend

`macro` names a tactic and says what it does in a single step. With `syntax` and `macro_rules` you separate the two things: first you declare the name, and then you keep adding **rules** to it, even in other files. That's just how the part of `get_elem_tactic` (Chapter 23) that you can extend is made: it's called `get_elem_tactic_extensible`.

```lean
import Mathlib

syntax "my_auto" : tactic
macro_rules | `(tactic| my_auto) => `(tactic| omega)
macro_rules | `(tactic| my_auto) => `(tactic| positivity)

example (n : ℕ) (h : n % 4 = 3) : n % 2 = 1 := by
  my_auto

example (x : ℝ) : 0 < x ^ 2 + 1 := by
  my_auto

example (x : ℝ) : x ≤ x ^ 2 + 1 := by
  my_auto
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Rules that pile up","etiqueta":"syntax · macro_rules","espera_error":true,"idea":"`my_auto` has two rules. Lean tries them starting with the **last** one added (`positivity`) and, if that fails, moves on to the one before (`omega`). Each new rule extends what the tactic can do.","notas":{"1":"`positivity` can't handle remainders; Lean moves on to the rule before, `omega`, which can.","2":"Here the last rule works, `positivity`.","3":"Neither works: *x* ≤ *x*² + 1 is neither a positivity goal nor linear arithmetic with natural numbers. The error is from the last one tried, `omega`."}},"archivo":"datos/trazas/25-tactics-4.json"}
```

- `syntax "my_auto" : tactic` only declares that a tactic with that name exists. Without any rules, using it would give the error “has not been implemented”.
- Each `macro_rules` adds a way to expand it. Lean tries them **from the newest to the oldest**, and keeps the first one that doesn't fail.
- That's how `get_elem_tactic` grows: Lean comes with some rules, and Mathlib (or you) can add others without touching the original ones. An open tactic, which each library teaches to do new things.

::::{div}
:class: afondo
### 5 · `elab`: a tactic that looks inside

`macro` only combines tactics that already exist. With `elab` you write a **program** that has access to everything: the goal, the hypotheses, the kernel. That's how `omega`, `simp` and `linarith` are made.

```lean
import Mathlib

open Lean Elab Tactic Meta in
elab "look_at_goal" : tactic => do
  let g ← getMainGoal
  logInfo m!"The goal is: {← g.getType}"

open Lean Elab Tactic Meta in
elab "my_assumption" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← g.getType
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if ← isDefEq d.type target then
        g.assign d.toExpr
        replaceMainGoal []
        return
  throwError "no hypothesis matches the goal"

example (a b : ℕ) (h1 : a < b) (h2 : b < 10) : b < 10 := by
  look_at_goal
  my_assumption

example (a b : ℕ) (h1 : a < b) : b < 10 := by
  my_assumption

theorem withMy (p : Prop) (hp : p) : p := by
  my_assumption

#print withMy
#print axioms withMy
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A program that builds the proof","etiqueta":"in depth · elab · TacticM · isDefEq · assign","espera_error":true,"idea":"`my_assumption` goes through the hypotheses one by one. When it finds one whose type is the goal, it uses it as the proof: it fills the goal with it (`assign`) and considers it closed. If it doesn't find any, it gives an error with the message you've written.","notas":{"1":"`look_at_goal` changes nothing: it only prints the goal in the messages. Lean warns you, quite rightly, that it doesn't change the goal.","2":"`my_assumption` goes through *a*, *b*, `h1`, `h2`… and `h2` matches the goal. Lean warns you that `h1` hasn't been used: it's true, the tactic chose `h2`.","3":"Without a hypothesis `b < 10`, the tactic finds nothing and throws its own error.","4":"The term it built is `fun p hp => hp`, and it doesn't depend on any axioms: the kernel has checked it like any other."}},"archivo":"datos/trazas/25-tactics-5.json"}
```

Line by line, this is what `my_assumption` does:

- `getMainGoal` gets the main goal, and `g.getType` gets its statement: what comes after `⊢`.
- `getLCtx` is the **local context**: everything above the line in the panel. The `for` loop goes through it, skipping the internal pieces that Lean doesn't show (`isImplementationDetail`).
- `isDefEq d.type target` asks whether the hypothesis's type is, by definition, the type of the goal. It's the same kind of comparison the kernel makes, calculating if need be.
- If it matches, `g.assign d.toExpr` **fills the hole** of the goal with the hypothesis: that's the term of the proof. `replaceMainGoal []` says that there are no goals left.
- If none matches, `throwError` gives an error with whatever message we like.

At the end, `#print withMy` shows what it built: `fun p hp => hp`, the same term we would have written by hand in Chapter 21. And `#print axioms withMy` says that it doesn't depend on any axioms. The tactic is ours, but it's the kernel that has checked the proof. It's the idea behind all of Part V, seen from the inside: **tactics propose, the kernel disposes**.
::::

:::{admonition} The same idea in three languages
:class: seealso
A tactic of your own that tries linear arithmetic and, if that fails, something else (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: macro
macro "linear" : tactic => `(tactic| first | omega | linarith)
example (x y : ℕ) (h : x + y ≤ 10) : x ≤ 10 := by linear
```

```coq
(* Rocq (Coq): Ltac *)
Require Import Lia.
Ltac linear := first [ lia | reflexivity ].
Lemma l1 (x y : nat) : x + y <= 10 -> x <= 10.
Proof. linear. Qed.
Ltac use_and_compute t := exists t; reflexivity.
Lemma l2 : exists n : nat, n * n = 49.
Proof. use_and_compute 7. Qed.
```

```isabelle
(* Isabelle: Eisbach (in ROOT: sessions "HOL-Eisbach") *)
theory Example imports Main "HOL-Eisbach.Eisbach" begin
method linear = (arith | simp)
lemma l1: "(x::nat) + y \<le> 10 \<Longrightarrow> x \<le> 10" by linear
end
```

All three systems let users define their own tactics, with a language designed for it: `macro` and `elab` in Lean, Ltac in Rocq, Eisbach in Isabelle. And the same holds in all three: the new tactic only proposes steps, and each system's kernel checks them. In Lean, moreover, the language of tactics is Lean itself: the same tool is used to prove theorems, to write programs and to write the tactics that prove them.
:::

## Connections

- The division of labor between kernel and tactics in Chapter 24 is what lets you write tactics without risk.
- The part of `get_elem_tactic` (Chapter 23) that you can extend is made with `macro_rules`, like `my_auto`.
- `refine ⟨?_, ?_⟩` (Chapters 12 and 19) and the holes `?_` are the goals a tactic leaves open; `g.assign` fills one in.
- The term `fun p hp => hp` is the one from Chapter 21: a tactic, in the end, builds an object.

## What is still missing

Part V ends here: we now know what a proof is (an object), where it lives (on a staircase of universes), who makes it (the tactics, ours included) and who checks it (the kernel, with three axioms). What's missing is to use it all together on something real. The two final projects close what the SageMath book left open: proving that the **exercise maker** always works, and proving that **RSA** decrypts what it encrypts. We start with the first.

## Exercises

1. **A tactic for closing.** Define `close_it` as `first | rfl | decide | omega` and use it on `2 + 2 = 4`, `7 ∣ 91` and `n ≠ 3` from `h : n > 5`.

2. **Three goals at once.** Prove `n < n + 1 ∧ n < n + 2 ∧ n < n + 3` in a single line, with `refine` and `<;>`.

3. **A witness for divisibility.** Use `use_and_compute` to prove `3 ∣ 12`. Why does it work, if `3 ∣ 12` has no “there exists” in sight?

4. **Fixing `linear`.** Define `linear2`, which also tries `positivity`, and use it to prove `0 ≤ x ^ 2`.

5. **One more rule.** Add a rule with `norm_num` to `my_auto` and prove `(2 : ℝ) ^ 10 = 1024`. Check that the first example in section 4 (`n % 2 = 1`) still works. If it doesn't, what fails, and how do you fix it?

6. **`repeat` and `repeat'`.** In section 2, which goals are left if you change `repeat'` to `repeat`? Why?

::::{div}
:class: afondo
7. **Counting hypotheses.** Use `elab` to write a tactic `count_hyps` that prints in the messages how many things there are above the line. Try it with `(a b : ℕ) (h : a < b) : a ≤ b`.

8. **What if the tactic gets it wrong?** Imagine that `my_assumption` had a bug and assigned to the goal a hypothesis that **doesn't** match. What would happen? Could it end up proving something false?
::::

## Answers

1. One line per example:
   ```lean
   macro "close_it" : tactic => `(tactic| first | rfl | decide | omega)
   example : 2 + 2 = 4 := by close_it
   example : 7 ∣ 91 := by close_it
   example (n : ℕ) (h : n > 5) : n ≠ 3 := by close_it
   ```
   `rfl` closes the first, `decide` the second and `omega` the third.
2. `example (n : ℕ) : n < n + 1 ∧ n < n + 2 ∧ n < n + 3 := by refine ⟨?_, ?_, ?_⟩ <;> omega`.
3. `example : 3 ∣ 12 := by use_and_compute 4`. It works because, by definition, `3 ∣ 12` means “there exists *c* with 12 = 3 · *c*”: `refine ⟨4, ?_⟩` sees that “there exists” when it unfolds the definition, and `norm_num` checks 12 = 3 · 4.
4. `macro "linear2" : tactic => `(tactic| first | omega | linarith | positivity)` and `example (x : ℝ) : 0 ≤ x ^ 2 := by linear2`.
5. With `macro_rules | `(tactic| my_auto) => `(tactic| norm_num)` you can prove `(2 : ℝ) ^ 10 = 1024`, but the example with remainders **stops working**: the new rule is tried first, and `norm_num` doesn't fail on `n % 2 = 1`, but it doesn't close it either. For `macro_rules`, “not failing” is enough, so it doesn't move on to the other rules, and the goal is left unproved. The fix is to require the rule to close the goal, with `done`:
   ```lean
   macro_rules | `(tactic| my_auto) => `(tactic| (norm_num; done))
   ```
   It's the same trick Lean uses in `get_elem_tactic`, with its rule `simp +arith; done`.
6. With `repeat constructor`, *p* and *q* ∧ *r* are left. `repeat` keeps applying `constructor` to the **first** goal; when it gets to *p*, which can't be split, it fails and stops, without looking at *q* ∧ *r*. That's why `all_goals assumption` fails on *q* ∧ *r*. `repeat'`, on the other hand, keeps going with the other goals too.

::::{div}
:class: afondo
7. One way to write it:
   ```lean
   open Lean Elab Tactic Meta in
   elab "count_hyps" : tactic => withMainContext do
     let n := (← getLCtx).foldl
       (fun (k : Nat) d => if d.isImplementationDetail then k else k + 1) 0
     logInfo m!"There are {n} hypotheses"
   ```
   With `(a b : ℕ) (h : a < b)`, it prints “There are 3 hypotheses”: it counts everything above the line, *a*, *b* and `h`. (You need the `(k : Nat)` so that Lean knows the 0 is a number.)
8. The kernel would reject it. The tactic only proposes a term; at the end, the kernel checks that its type is the statement of the theorem, and if it doesn't match, it gives an error. A buggy tactic can fail, but it can't pass off a false theorem as a true one. (To get something false past the kernel you'd need a false axiom, and `#print axioms` gives it away, as in Chapter 24.)
::::
