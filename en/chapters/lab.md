---
title: The Lean lab
subtitle: Pick a proof and watch it think
description: The lab for the book Mirar y ver · Lean 4. The proofs from the chapters, tactic by tactic, with whatever changes in the goals panel at each step, and a button to keep going in the official Lean editor.
site:
  hide_outline: true
---

Pick a proof from the book and go through it tactic by tactic. On one side is the code, with the tactic for each step highlighted. On the other is the goals panel, with what has changed: the hypothesis that appears, the one that goes away, the part of the goal that `rw` rewrites, the goal that gets closed. When you feel like changing something, **Now you try ↗** opens the same proof in the official Lean editor so you can write your own.

::::{div}
:class: col-page-right
```{anywidget} ../widgets/laboratorio.mjs
{"config":{}}
```
::::

## How it works

- **Step ▶** applies the next tactic (in programs without tactics, like the ones with `#eval`, it runs the next command, and Lean's answer appears in **Lean messages**), **◀** goes back and **Play** moves forward on its own. With the keyboard: → and ← to move, P to play, Home to go back to the start.
- **Two views.** In **Panel** you see the state after each tactic, with the changes marked, and a ribbon with all the tactics so you can jump to any of them. In **Film** each state is a frame: you see the whole proof at a glance and move through it with the slider or by tapping a frame. You change views with the switch or with the V key, and your choice is remembered.
- **How the changes are marked.** What's new is in green, what goes away is crossed out and what changes is in amber, with the old version in smaller type above it. The tags sum up the step: “+ h : n = 3”, “− h”, “✓ goal closed”, “splits into 2 goals”.
- **Prediction mode.** Before showing you the result of each tactic, the lab asks you what will change. Think about it and press **Step ▶**.
- **Present** (F key) makes the lab full screen for class.
- **There's nothing to install and nothing to wait for.** Lean checked every proof when the book was built and saved the panel after each tactic. The lab just plays it back, so it works just as well on a phone.
- **Now you try ↗** opens the proof at [live.lean-lang.org](https://live.lean-lang.org), with the stable version of Lean and Mathlib. The book was checked with Lean 4.36.0; if the editor has moved on to a newer version, the lab tells you. In the editor, real Lean is running, on a server: change a tactic, put the cursor at the end of a line and look at the panel on the right.
- **When you open the editor**, a pink box pops up (“Don't trust proofs…”) and covers the panel on the right. Close it with the ✕ or with “Don't show this again”. Then put the cursor on a line and read Lean's answer in that panel.
- **The colors in the editor.** Lean underlines each line according to what it has to say. A **blue** underline is a message, such as the result of an `#eval`: it isn't an error. A **yellow** underline is a warning: Lean accepts the line, but something isn't right (a `sorry`, for example). A **red** underline is an error: that line isn't accepted.
- **In the book →** takes you to the section of the chapter where that proof is explained.

All the proofs in the book are here: the five parts and the two projects. The list is organized by part and chapter, and the chapter you're in is open. The ones the book marks “In depth” have the same black label. The ones with an error on purpose tell you so next to the editor button, and you can fix them in the editor.
