---
title: Mirar y ver · Lean 4
subtitle: how your code thinks
---

A book for learning to prove things with Lean 4 by watching how each proof thinks: tactic by tactic, with what you know and what you're missing always in view. *Mirar y ver* is Spanish for “to look and to see”. This is the fifth book in the collection, after the ones on Python, R, Julia and SageMath, and it follows the same method. Each idea starts from a familiar situation, is built with code and is checked by visualizing every step.

Lean 4 is a programming language and, above all, a **proof assistant**: a program that checks, step by step and without taking anybody's word for it, that a mathematical proof is correct. With its library **Mathlib**, an enormous collection of computer-checked mathematics written and reviewed by an open community, you can prove anything from the fact that addition commutes to research results.

The earlier books in the collection ended with the same thing still missing. A computer can check a thousand cases, but that isn't proving that something holds for all of them. This book starts right there.

## One book, two routes

Like the IB courses, with their standard level and their higher level, this book has **two routes** that live side by side on the same pages.

- The **core route** is the one everybody follows: the idea with a worked example, the proof visualized step by step and the exercises. It works for class and for learning on your own.
- The **In depth** sections have a black label. They explain how Lean works internally and how professionals work with it. You can skip them without losing the thread.

Choose your route here. Your choice is remembered throughout the book, and you can change it whenever you like from any chapter.

```{anywidget} ./widgets/rutas.mjs
{}
```

## What's here now

The book is complete: five parts and two projects. Start with [How to read this book](chapters/00-how-to-read.md), which has the first visualized proof, and go on to [Lean as a calculator](chapters/01-calculator.md). In the [lab](chapters/lab.md) you have all the proofs together, with whatever changes at each step marked and a button to keep going in the Lean editor. The complete plan:

| Part | Chapters |
|---|---|
| I · First steps | [Lean as a calculator](chapters/01-calculator.md) · [Functions and definitions](chapters/02-functions.md) · [Propositions and proofs](chapters/03-propositions.md) · [The goals panel](chapters/04-goals-panel.md) · [Rewriting: `rw` and `simp`](chapters/05-rewriting.md) |
| II · Logic | [Implication and conjunction](chapters/06-implication.md) · [Disjunction and cases](chapters/07-disjunction.md) · [Negation and contradiction](chapters/08-negation.md) · [For all and there exists](chapters/09-quantifiers.md) · [Equality and `calc`](chapters/10-calc.md) |
| III · Induction and numbers | [Induction](chapters/11-induction.md) · [Divisibility and primes](chapters/12-divisibility.md) · [Inequalities](chapters/13-inequalities.md) · [Algebra with `ring`](chapters/14-ring.md) · [Congruences and Fermat](chapters/15-congruences.md) |
| IV · Mathematics with Mathlib | [Sets](chapters/16-sets.md) · [Functions: injective and surjective](chapters/17-injective.md) · [Sequences and limits](chapters/18-sequences.md) · [Continuity and derivatives](chapters/19-continuity.md) · [Searching in Mathlib](chapters/20-searching.md) |
| V · Inside Lean | [Propositions as types](chapters/21-propositions-as-types.md) · [Dependent types and universes](chapters/22-universes.md) · [What `simp`, `omega` and `decide` do](chapters/23-automation.md) · [The kernel and the axioms](chapters/24-kernel.md) · [Your own tactics](chapters/25-tactics.md) |
| Projects | [Proving that the exercise maker works](chapters/26-exercise-maker.md) · [RSA proved](chapters/27-rsa.md) |

The two projects close what the SageMath book left open. There, an exercise maker checked with examples that the discriminant was always a perfect square, and RSA correctly decrypted every message that was tried. Here you prove that it has to be that way, always.

:::{note} How to cite this book
Chanes Espigares, A. (2026). *Mirar y ver · Lean 4 · cómo piensa tu código* (version 0.1.0). AC Institut. [https://doi.org/10.5281/zenodo.25641599](https://zenodo.org/records/25641599)

That reference is for the original Spanish edition; you're reading its English translation. The version cited is stored on Zenodo and doesn't change. To recommend the book, use [https://doi.org/10.5281/zenodo.25641598](https://zenodo.org/records/25641598), which always leads to the latest one.
:::

:::{note} License
Text, diagrams, design and lab: [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/deed.en) © Antonio Chanes Espigares. In addition, the example programs and proofs in the book and in the lab may be freely copied, changed and shared for learning or teaching.
:::
