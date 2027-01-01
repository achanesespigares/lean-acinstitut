---
title: How to read this book
subtitle: The goals panel, the two routes and Lean in the browser
---

Every chapter follows the same path, the steps of the genetic-constructive method:

1. A familiar **starting point**.
2. The **question** that generalizes it.
3. The smallest **idea** that holds it up.
4. **Building it**, with Lean.
5. The **connections** to other topics.
6. **What is still missing**: something the chapter leaves open, which leads to the next one.

## The two routes

What isn't essential goes in sections marked **In depth**, with their black label and a line down the left side. If you follow the core route, you can hide them with the switch at the start of every chapter. That way, what you read never skips a step.

```{anywidget} ../widgets/rutas.mjs
{}
```

:::{div}
:class: afondo
This is an “In depth” section. If you choose the core route, it disappears from the page.
:::

## Proving things with a computer

In the earlier books, the viewer showed the **memory** of a program: the value of each variable on each line. That isn't how you look at a proof in Lean. What matters at each moment is something else:

- **what you know**: the data and the hypotheses;
- **what you're missing**: what still has to be proved, the **goal**.

Each line of a proof is a **tactic**: a command that turns the goal into a simpler one, or splits it into several, or closes it. When there are no goals left, Lean accepts the proof. And if a tactic doesn't work, Lean says so on that very line.

This is what the goals panel in the Lean editor shows, and it's what the viewer in this book shows.

## The viewer

Below the key proofs there is a viewer. What you see isn't drawn by hand: it comes from running the proof through real Lean, with Mathlib, and saving the goals panel before and after each tactic. The recordings are the ones made for the original book, in Spanish: in this edition, only the names and the text in the programs have been translated.

This is the first one. It proves that the square of an even number is even. You don't need to understand every tactic yet: just watch how the panel changes.

:::{tip} Predict
If *n* = *k* + *k*, how do you write *n*² as a number plus itself?
:::

```lean
import Mathlib

theorem square_of_even (n : ℕ) (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, hk⟩ := h
  use 2 * k ^ 2
  rw [hk]
  ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The square of an even number is even","etiqueta":"obtain · use · rw · ring","idea":"Four tactics, four changes in the panel. Watch what appears above the line (what you know) and what changes on the `⊢` line (what you're missing).","notas":{"1":"In Mathlib, `Even n` means that *n* is a number plus itself: there exists a `k` with `n = k + k`. `obtain` gets that `k` and that equality, which it calls `hk`.","2":"For `n ^ 2` to be even, you have to give the number that, added to itself, gives `n ^ 2`. Here we propose `2 * k ^ 2`.","3":"Where it said `n`, it now says `k + k`: that's what `hk` states.","4":"What's left is an algebraic identity, (*k* + *k*)² = 2*k*² + 2*k*², and `ring` checks it by expanding both sides."}},"archivo":"datos/trazas/00-how-to-read-1.json"}
```

This is how you use it:

- **Step ▶** runs the next tactic; **◀** goes back; **Play** moves forward on its own.
- In **Proof**, the tactic that just ran has a burgundy box around it, and its line is highlighted.
- The **goals panel** shows each goal the way Lean writes it. Above the line is what you know: `n k : ℕ` says that *n* and *k* are natural numbers; `hk : n = k + k` is a hypothesis called `hk`. Below it, after `⊢`, is what you're missing.
- At the top you see the goals **before the tactic**, and below them, the goals **after** it. A new hypothesis is highlighted in green; if the goal changes, it's highlighted in burgundy.
- If a tactic leaves several goals, they all appear, each with the name of its **case**. When there are none left, the panel says so: **proved**.
- **Lean messages** shows what Lean writes: the results of `#eval`, the warnings and the errors, each with its line number.
- **Prediction mode** covers the goals after the tactic until the next step, so you can think about them before you see them. **Present** makes the viewer full screen, for class.
- **Real Lean ↗** opens the same proof in the Lean editor in your browser, at [live.lean-lang.org](https://live.lean-lang.org), with the stable version of Lean and Mathlib. There you can change it and see what Lean says: if you put the cursor at the end of a line, the panel on the right shows the goals at that point. There's nothing to install.

In this example, `obtain` gets the number *k* with *n* = *k* + *k* out of the hypothesis. `use` proposes 2*k*², because (*k* + *k*)² = 4*k*² = 2*k*² + 2*k*². `rw` replaces *n* with *k* + *k*, and `ring` checks the algebra.

Lean doesn't take anybody's word for it: if you had proposed 3*k*² instead of 2*k*², `ring` would have failed, and Lean would have given an error.

## The lab

The [lab](lab.md) brings the book's proofs together in one place. You go through them tactic by tactic, with whatever changes in the panel marked at each step, and from there you can open them in the Lean editor to write your own.

## The same idea in three languages

Lean isn't the only proof assistant. Some chapters have a box with the same proof written in **Lean**, in **Rocq** (formerly called Coq) and in **Isabelle**. It lets you see what is specific to Lean and what they all have in common.

## What you need

You don't need to install anything: every viewer has its **Real Lean ↗** button. If you want to work on your own computer, the book has been checked with **Lean 4.36.0** and **Mathlib** version v4.36.0.
