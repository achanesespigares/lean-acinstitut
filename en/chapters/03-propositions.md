---
title: Propositions and proofs
subtitle: Stating isn't proving, and Lean can tell the two apart
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

“2 + 2 = 4” and “2 + 2 = 5” are two sentences with the same form. One is true and the other is false, but you can **say** both of them. On an exam, writing the first one isn't enough: you have to justify it.

In mathematics, a statement and its proof are different things. Lean takes this literally: statements have a type of their own, and proofs are objects that Lean checks one by one.

## The question

What is a statement to Lean? What counts as proving it? And how do you state something about **all** numbers, such as “*n* + 0 = *n* for any *n*”, which an earlier chapter left open?

## The idea

- A **proposition** is a statement. Its type is `Prop`. `2 + 2 = 4` is a proposition, and so is `2 + 2 = 5`: saying something false isn't a syntax error.
- A **theorem** puts a proposition together with its **proof**:

```text
theorem two_plus_two : 2 + 2 = 4 := by rfl
        ─────┬──────   ────┬────    ──┬───
            name      proposition   proof
```

- To talk about all numbers you use **∀**, which reads “for all”: `∀ n : ℕ, n + 0 = n`.
- To prove something with ∀, you start just as you would on the board: “let *n* be any natural number”. In Lean, that's the tactic `intro n`.

:::{important} You can use a theorem once it's proved
A theorem with a name is like a result from the textbook: you can cite it in another proof. And if you give it numbers, you get the proof of that specific case.
:::

## Building it

### 1 · Propositions

:::{tip} Predict
What type will `#check` give for `2 + 2 = 5`, which is false?
:::

```lean
import Mathlib

#check 2 + 2 = 4
#check 2 + 2 = 5
#check ∀ n : ℕ, n + 0 = n
#eval decide (2 + 2 = 5)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Statements have a type","etiqueta":"Prop · ∀ · decide","idea":"You can write a proposition whether it's true or false. `#check` doesn't tell you if it's true: only that it's a proposition, of type `Prop`.","notas":{"1":"A statement is an object of type `Prop`.","2":"False, but correctly written: it's also of type `Prop`. Stating isn't proving.","3":"`∀ n : ℕ` reads “for every natural number *n*”. Lean writes the parentheses: `∀ (n : ℕ)`.","4":"`decide` calculates whether the statement is true: here, `false`."}},"archivo":"datos/trazas/03-propositions-1.json"}
```

- `#check 2 + 2 = 4` and `#check 2 + 2 = 5` give the same answer: `… : Prop`. Both are propositions, even though only one is true.
- `#check ∀ n : ℕ, n + 0 = n` answers `∀ (n : ℕ), n + 0 = n : Prop`. With ∀, a single proposition talks about infinitely many numbers.
- `decide (2 + 2 = 5)` gives `false`. For statements about specific numbers, Lean can calculate whether they're true. For a statement about every natural number, it can't: it would have to try infinitely many cases.

### 2 · Theorems and the `intro` tactic

```lean
import Mathlib

theorem two_plus_two : 2 + 2 = 4 := by
  rfl

theorem for_all : ∀ n : ℕ, n + 0 = n := by
  intro n
  rfl
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"From a specific statement to a “for all” statement","etiqueta":"theorem · intro · rfl","idea":"In the second theorem, watch how the panel changes with `intro n`: the ∀ disappears from the goal and `n : ℕ` appears above the line.","notas":{"1":"2 + 2 and 4 are equal by definition: calculating is enough.","2":"“Let *n* be any natural number.” From here on, `n` is a fixed but unknown number, and the goal is only about it.","3":"Because of the way addition is defined in Lean, *n* + 0 reduces to *n*, whatever *n* is."}},"archivo":"datos/trazas/03-propositions-2.json"}
```

- `two_plus_two` is proved with `rfl`: the two sides are equal once you calculate.
- In `for_all`, the goal starts out as `∀ (n : ℕ), n + 0 = n`. After `intro n`, `n : ℕ` appears above the line and the goal becomes `n + 0 = n`. It's the “let *n* be any natural number” you write on the board.
- `rfl` closes the goal for that arbitrary *n*, and so it's proved for all of them. It works because, in Lean, *n* + 0 reduces to *n* by the very definition of addition (the In depth section explains it).

### 3 · Using a theorem

```lean
import Mathlib

theorem commutes (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b

example : 3 + 5 = 5 + 3 := by
  exact commutes 3 5

#check commutes
#check commutes 3 5
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Citing a theorem","etiqueta":"exact · Nat.add_comm","idea":"`Nat.add_comm` is a theorem that already comes with Lean. `commutes` cites it, and then the `example` cites `commutes`. At the end, `#check` shows what `commutes 3 5` is: the proof of a specific case.","notas":{"1":"`Nat.add_comm a b` is the proof of `a + b = b + a` that comes with Lean: `exact` hands it over as is.","2":"`commutes 3 5` is the proof of `3 + 5 = 5 + 3`: exactly what is being asked for."}},"archivo":"datos/trazas/03-propositions-3.json"}
```

- `Nat.add_comm` is a theorem that already comes with Lean: addition of natural numbers is commutative. `exact Nat.add_comm a b` hands over that proof and closes the goal.
- In the `example`, `exact commutes 3 5` uses the theorem you've just proved, with *a* = 3 and *b* = 5.
- `#check commutes` writes the signature of the theorem: `commutes (a b : ℕ) : a + b = b + a`.
- `#check commutes 3 5` answers `commutes 3 5 : 3 + 5 = 5 + 3`. What comes after the colon is the type, and the type of this proof is the statement it proves. In Lean, **the type of a proof is what it proves**. Part V comes back to this idea.

### 4 · Leaving a hole: `sorry`

What the previous chapter left open was 2 · `sumTo n` = *n* · (*n* + 1) for all *n*. We don't know how to prove it yet, but we can **state** it, and use it in the meantime.

```lean
import Mathlib

def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem sumTo_formula (n : ℕ) : 2 * sumTo n = n * (n + 1) := by
  sorry

theorem uses_it (n : ℕ) : 2 * sumTo n = n * n + n := by
  rw [sumTo_formula]
  ring

#print axioms uses_it
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"An unfinished theorem","etiqueta":"sorry · rw · #print axioms","idea":"`sorry` covers up the goal without proving it. Lean accepts it, but with a warning, and it leaves the mark on everything that uses it.","notas":{"2":"`rw [sumTo_formula]` changes `2 * sumTo n` to `n * (n + 1)`, using the unfinished theorem.","3":"The proof of `uses_it` is complete… if `sumTo_formula` is true. `#print axioms` will tell."}},"archivo":"datos/trazas/03-propositions-4.json"}
```

- `sorry` closes the goal without proving it. Lean accepts it and writes a warning: *declaration uses `sorry`*.
- `uses_it` cites `sumTo_formula` with `rw`, which changes `2 * sumTo n` to `n * (n + 1)`, and `ring` finishes it off.
- `#print axioms uses_it` answers `'uses_it' depends on axioms: [propext, sorryAx]`. `sorryAx` gives away that somewhere along the chain there is a `sorry`. Lean doesn't forget the holes.
- `sorry` is for working from the top down: you state the intermediate steps, check that they fit together and fill them in later. Part III, with induction, will fill in this one.

::::{div}
:class: afondo
### 5 · Why *n* + 0 works and 0 + *n* doesn't

`rfl` proved `n + 0 = n`. What about `0 + n = n`, which is just as true?

```lean
import Mathlib

example (n : ℕ) : n + 0 = n := by
  rfl

example (n : ℕ) : 0 + n = n := by
  rfl

example (n : ℕ) : 0 + n = n := by
  simp
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"rfl only sees what the definition says","etiqueta":"in depth · rfl · simp","espera_error":true,"idea":"Addition of natural numbers is defined by looking at the second number. With *n* + 0, Lean knows what to do; with 0 + *n*, it doesn't, because it can't tell whether *n* is 0 or the number after another one.","notas":{"1":"*n* + 0 reduces to *n* by the first rule of addition.","2":"0 + *n* can't be reduced without knowing what *n* looks like.","3":"`simp` uses a theorem that's already proved, `zero_add`: 0 + *n* = *n*."}},"archivo":"datos/trazas/03-propositions-5.json"}
```

In Lean, addition of natural numbers is defined by recursion **on the second number**, with two rules:

- *n* + 0 = *n*;
- *n* + (*m* + 1) = (*n* + *m*) + 1.

With `n + 0`, the first rule applies directly: that's why `rfl` works. With `0 + n`, neither rule fits, because Lean can't tell whether `n` is 0 or the number after another one. `rfl` fails: Lean says that `0 + n` *is not definitionally equal* to `n`, that is, that they aren't equal by definition.

`simp` does prove it: it doesn't calculate, it uses a theorem that's already proved, `zero_add`. That theorem, in turn, is proved by **induction**.

The difference between “equal by definition” and “equal by a theorem” is one of the first things you notice when you prove things with a computer. On the board, both look equally obvious.
::::

:::{admonition} The same idea in three languages
:class: seealso
“For every natural number *n*, *n* + 0 = *n*” (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: addition looks at the second number, and rfl is enough
theorem plus_zero : ∀ n : ℕ, n + 0 = n := by
  intro n
  rfl
```

```coq
(* Rocq (Coq): addition looks at the first number; you need a theorem *)
Require Import Arith.
Theorem plus_zero : forall n : nat, n + 0 = n.
Proof. intro n. apply Nat.add_0_r. Qed.
```

```isabelle
(* Isabelle: free variables stand for every n *)
lemma plus_zero: "n + 0 = (n::nat)" by simp
```

In Rocq it's exactly the other way around: its addition is defined by looking at the **first** number, so `0 + n = n` works with `reflexivity`, and `n + 0 = n` doesn't (Rocq says *Unable to unify "n" with "n + 0"*). It's the same mathematical truth, and in each proof assistant a different side of it is easy. Isabelle settles it with `simp`, and writes the theorem as `?n + 0 = ?n`: the `?n` means that it holds for any *n*.
:::

## Connections

- In Chapter 1, `decide` checked statements about specific numbers by calculating. With a ∀ over all the natural numbers, you can't calculate anymore: you have to reason.
- `intro n` is the “let *n* be any natural number” of every proof. Part II will use it with implications: to prove “if *p*, then *q*”, you assume *p*.
- `#check commutes 3 5` showed that the type of a proof is what it proves. That's the idea of **propositions as types**, in Part V.
- `sorry` and `#print axioms` come back in Part V, when we talk about what you have to accept in order to trust a proof.

## What is still missing

In this chapter Lean wrote out the goals panel, and we only looked at it in passing. But what exactly does each line mean: the names above the line, the `⊢`, the cases? And what happens when there are several goals at once? The next chapter, **The goals panel**, takes its time explaining it.

## Exercises

1. **What type?** What does `#check 3 < 2` answer?

2. **True?** What about `#eval decide (3 < 2)`?

3. **A specific theorem.** Prove that 10 − 3 = 7.

4. **For all.** Prove `∀ n : ℕ, n * 1 = n`. Does `rfl` work after `intro n`?

5. **Citing.** Use the theorem `commutes` to prove that 10 + 20 = 20 + 10.

6. **The type of a proof.** What does `#check commutes 10 20` answer?

::::{div}
:class: afondo
7. **Equal, but not by definition.** Explain why `rfl` proves `n + 0 = n` and not `0 + n = n`. Is it the same in Rocq?

8. **The trail of a hole.** What does `#print axioms` say about a theorem that has no `sorry` at all, like `commutes`?
::::

## Answers

1. `3 < 2 : Prop`. It's a proposition, even though it's false.
2. `false`.
3. `example : 10 - 3 = 7 := by decide`.
4. `intro n` and then `simp`. `rfl` doesn't work: Lean says that `n * 1` isn't equal to `n` by definition, because multiplication of natural numbers is defined in terms of addition, and *n* · 1 gets stuck at 0 + *n*, the same problem as in the In depth section.
5. `example : 10 + 20 = 20 + 10 := by exact commutes 10 20`.
6. `commutes 10 20 : 10 + 20 = 20 + 10`: the proof of that specific case.

::::{div}
:class: afondo
7. In Lean, addition is defined by looking at the second number: *n* + 0 = *n* is one of its rules, and `0 + n` doesn't fit any of them as long as you don't know what *n* looks like. In Rocq it's the other way around: its addition looks at the first number, and `reflexivity` proves `0 + n = n` but not `n + 0 = n`.
8. `'commutes' does not depend on any axioms`: it doesn't use `sorry` or any axiom.
::::
