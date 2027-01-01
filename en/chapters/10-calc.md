---
title: Equality and calc
subtitle: Chains of equalities and inequalities, written the way you would on the board
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Many proofs are a single long calculation:

*a* + *b* = 2*b* + *b* = 3*b* = 9.

Each equals sign is a step, and each step has its reason: the first holds because *a* = 2*b*, the second by algebra, and the third because *b* = 3. On the board we write the chain and, if needed, the justification next to it.

You can do the same with `rw`, but the proof ends up as a list of commands that doesn't look like the calculation. Lean has a way to write the chain as is: `calc`.

## The question

What properties of equality does Lean use, and how do you call on them? How do you write a chain of equalities, or of inequalities, with the justification for each link? And what happens if a link is wrong?

## The idea

Equality has three basic properties, and Lean gives them names:

- **Reflexive**: *a* = *a*. It's `rfl`.
- **Symmetric**: if *a* = *b*, then *b* = *a*. With `h : a = b`, it's `h.symm`, or the tactic `symm`.
- **Transitive**: if *a* = *b* and *b* = *c*, then *a* = *c*. It's `h1.trans h2`.

`calc` applies the transitive property as many times as needed. Each link has its justification after `:=`, and the underscore `_` repeats the end of the previous link:

```text
calc a + b = 2 * b + b := by rw [h1]     ← first link, in full
  _ = 3 * b              := by ring      ← _ is “2 * b + b”
  _ = 9                  := by rw [h2]   ← _ is “3 * b”
```

:::{important} calc accepts inequalities
A chain can mix `=`, `≤` and `<`. Lean knows what the conclusion is: if there is at least one `<`, the result is `<`; if there is some `≤` and no `<`, it's `≤`.
:::

## Building it

### 1 · The properties of equality

:::{tip} Predict
With `h1 : a = b` and `h2 : b = c`, what is the goal after `symm`, if it was `c = a`?
:::

```lean
import Mathlib

example (a b c : ℕ) (h1 : a = b) (h2 : b = c) : c = a := by
  rw [h1, h2]

example (a b c : ℕ) (h1 : a = b) (h2 : b = c) : c = a := by
  symm
  exact h1.trans h2

example (a b c : ℕ) (h1 : a = b) (h2 : b = c) : c = a :=
  (h1.trans h2).symm
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Reflexive, symmetric, transitive","etiqueta":"symm · trans · rfl","idea":"Three ways to get to `c = a`: rewriting, flipping the goal with `symm` and chaining with `trans`, or writing the proof directly.","notas":{"1":"`rw` changes `a` to `b` and then `b` to `c`: that leaves `c = c`, which is closed with `rfl`.","2":"`symm` flips the goal: `c = a` becomes `a = c`.","3":"`h1.trans h2` chains `a = b` and `b = c` into `a = c`."}},"archivo":"datos/trazas/10-calc-1.json"}
```

- `rw [h1, h2]` works, but it doesn't say which property is being used: it rewrites until both sides match.
- `symm` flips the goal. `h.symm` flips a hypothesis: if `h : a = b`, then `h.symm : b = a`.
- `h1.trans h2` chains two equalities when the end of the first is the start of the second.
- The third example doesn't use tactics: `(h1.trans h2).symm` is the whole proof. From `a = b` and `b = c` you get `a = c` and, flipping it, `c = a`.

### 2 · A chain of equalities

```lean
import Mathlib

example (a b : ℕ) (h1 : a = 2 * b) (h2 : b = 3) : a + b = 9 := by
  calc a + b = 2 * b + b := by rw [h1]
    _ = 3 * b := by ring
    _ = 9 := by rw [h2]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The calculation, with its reasons","etiqueta":"calc · _ · :=","idea":"Each link in `calc` is a small goal with its own proof. Lean checks that the chain starts at `a + b`, ends at `9` and that every link is proved.","notas":{"2":"First link: `a + b = 2 * b + b`, because *a* = 2*b*.","3":"Second: `2 * b + b = 3 * b`. The `_` is the end of the previous link. It's algebra: `ring`.","4":"Third: `3 * b = 9`, because *b* = 3."}},"archivo":"datos/trazas/10-calc-2.json"}
```

- The first line of the `calc` writes the link in full: `a + b = 2 * b + b`. The following ones start with `_`, which repeats the right side of the previous link.
- What comes after `:=` is the proof of that link, and it can be anything: a tactic (`by rw [h1]`), a theorem or a hypothesis.
- Lean checks three things: that every link is proved, that the chain starts with the left side of the goal (`a + b`) and that it ends with the right side (`9`).
- The proof reads the way it would on the board, and in the panel each link appears as a small goal, with its context.

### 3 · Chains of inequalities

:::{tip} Predict
A chain with `=`, `≤`, `≤`, `=`. What relation does it prove between the start and the end?
:::

```lean
import Mathlib

example (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  calc a ^ 2 = a * a := by ring
    _ ≤ a * b := by nlinarith
    _ ≤ b * b := by nlinarith
    _ = b ^ 2 := by ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Mixing = and ≤","etiqueta":"calc · ≤ · nlinarith","idea":"A chain can mix equalities and inequalities. With some `≤` and no `<`, the chain proves `≤` between the start and the end.","notas":{"2":"*a*² is written as *a* · *a*: algebra.","3":"*a* · *a* ≤ *a* · *b*, because *a* ≤ *b* and *a* ≥ 0: multiplying by a nonnegative number doesn't change the direction.","4":"*a* · *b* ≤ *b* · *b*: now we multiply by *b*, which is also ≥ 0 (because 0 ≤ *a* ≤ *b*).","5":"And *b* · *b* is *b*²."}},"archivo":"datos/trazas/10-calc-3.json"}
```

- The chain proves *a*² ≤ *b*², which is the goal. Lean combines the links: `=` with `≤` gives `≤`, and `≤` with `≤` gives `≤`.
- Each inequality is justified with `nlinarith`, which can multiply inequalities by each other: from 0 ≤ *a* and *a* ≤ *b* it gets *a* · *a* ≤ *a* · *b*.
- Without the hypothesis `ha`, the result is false: with *a* = −3 and *b* = 1, *a* ≤ *b*, but *a*² = 9 > 1 = *b*². That's why the proof needs it.

### 4 · A badly justified link

What happens if the calculation is right but the reason for one link isn't?

```lean
import Mathlib

example (x : ℝ) (h : x = 2) : x ^ 2 + 1 = 5 := by
  calc x ^ 2 + 1 = 2 ^ 2 + 1 := by rw [h]
    _ = 4 + 1 := by rw [h]
    _ = 5 := by norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Lean points to the link that fails","etiqueta":"calc · error","espera_error":true,"idea":"The second link is true (2² + 1 = 4 + 1), but its justification doesn't work: `rw [h]` looks for an *x* that is no longer there. Lean marks exactly that link; the others are fine.","notas":{"2":"Good: *x* becomes 2.","3":"In `2 ^ 2 + 1 = 4 + 1` there is no *x*: `rw [h]` has nothing to change. Here you'd need `norm_num`.","4":"This link is fine. Lean keeps checking even though another one has failed."}},"archivo":"datos/trazas/10-calc-4.json"}
```

- The error appears on the second link, and only there: *did not find an occurrence of the pattern x*. It's the `rw` error from Chapter 5.
- The calculation is correct, but the justification isn't. Lean doesn't accept a link just because it's true: you need a proof that works.
- Lean keeps checking the other links, and the third one is fine. In a long chain, the error says exactly where to look.
- To fix it, just change `by rw [h]` to `by norm_num` in the second link.

::::{div}
:class: afondo
### 5 · What `=` is to Lean

In Lean, equality isn't a magical primitive: it's defined, like `Even` or `∃`.

```lean
import Mathlib

#print Eq

example (n m : ℕ) (h : n = m) (hn : n > 3) : m > 3 := h ▸ hn

example (n m : ℕ) (h : n = m) (hn : n > 3) : m > 3 := by
  subst h
  exact hn
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"An equality lets you swap one thing for another anywhere","etiqueta":"in depth · Eq · ▸ · subst","idea":"`Eq` is a type with only one way to build it: `Eq.refl a : a = a`. Everything else comes from there, including the rule that with `n = m` you can change *n* to *m* in any statement.","notas":{"1":"`subst h` makes *m* disappear: it replaces it with *n* throughout the panel, and `h` is no longer needed.","2":"And the goal is exactly `hn`."}},"archivo":"datos/trazas/10-calc-5.json"}
```

`#print Eq` answers that `Eq` is an **inductive** type with a single constructor: `Eq.refl : ∀ {α : Sort u_1} (a : α), a = a`. The only way to make a proof of equality is reflexivity: *a* = *a*. And `rfl` is just that, `Eq.refl` with whichever *a* is needed.

So how do you prove `2 + 2 = 4`? With `Eq.refl 4`: Lean calculates `2 + 2`, sees that it's `4`, and accepts it as `4 = 4`. It's the equality **by definition** of Chapter 3.

That definition gives the rule that `rw` uses: if `h : n = m`, you can replace *n* with *m* in any statement about *n*. Written by hand it's `h ▸ hn`: the triangle carries `hn : n > 3` along `h` and gives `m > 3`. `subst h` does the same in the panel: it removes *m* and leaves everything in terms of *n*.

`symm` and `trans` aren't axioms: they're theorems proved from `Eq.refl` and this substitution rule.
::::

:::{admonition} The same idea in three languages
:class: seealso
The chain *a* + *b* = 2*b* + *b* = 3*b* = 9, with *a* = 2*b* and *b* = 3 (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: calc, with _ for the previous link
example (a b : ℕ) (h1 : a = 2 * b) (h2 : b = 3) : a + b = 9 := by
  calc a + b = 2 * b + b := by rw [h1]
    _ = 3 * b := by ring
    _ = 9 := by rw [h2]
```

```coq
(* Rocq (Coq): transitivity sets the point in between *)
Require Import Lia.
Goal forall a b : nat, a = 2 * b -> b = 3 -> a + b = 9.
Proof.
  intros a b h1 h2.
  transitivity (2 * b + b). { rewrite h1. reflexivity. }
  transitivity (3 * b). { lia. }
  rewrite h2. reflexivity.
Qed.
```

```isabelle
(* Isabelle: also ... finally, with ... for the previous link *)
lemma
  assumes h1: "a = 2 * b" and h2: "b = (3::nat)"
  shows "a + b = 9"
proof -
  have "a + b = 2 * b + b" using h1 by simp
  also have "... = 3 * b" by simp
  also have "... = 9" using h2 by simp
  finally show ?thesis .
qed
```

Isabelle has almost the same thing as `calc`: each link is a `have`, the dots `...` repeat the end of the previous one (Lean's `_`), `also` chains them and `finally` draws the conclusion. Rocq has no chain like this built in: `transitivity (2 * b + b)` sets a point in between and leaves two goals, one on each side, and you repeat it for each link.
:::

## Connections

- `rw`, from Chapter 5, rests on the substitution rule of `Eq`: with `h : a = b`, it changes *a* to *b* in the goal. It's `h ▸` applied by a tactic.
- `rfl` and the equality “by definition” of Chapter 3 are `Eq.refl`.
- `calc` comes back in Chapter 13, on inequalities, and in Part IV, in the estimates for limits and continuity.
- `Eq` as an inductive type comes back in Part V, along with `∧`, `∨` and `∃`, which are inductive types too.

## What is still missing

With Part II we have all the pieces of logic: the connectives, the quantifiers, equality and chains. But there are statements that none of them is enough to prove. How do you prove that 1 + 2 + ⋯ + *n* = *n*(*n* + 1)/2 **for every** *n*? With `intro n`, *n* is an arbitrary number, and no calculation works for all of them at once. You need a new tool, the one that closes the theorem Chapter 3 left with `sorry`: **induction**. Part III starts.

## Exercises

1. **Flipping it.** With `h : 5 = x`, prove `x = 5` in two ways: with `symm` and without tactics.

2. **Chaining.** With `h1 : a = b` and `h2 : b = 7`, prove `a = 7` without tactics.

3. **A square.** With `h : y = x + 1` and `x y : ℝ`, prove `y ^ 2 = x ^ 2 + 2 * x + 1` with a `calc` of two links.

4. **An inequality.** With `hx : x ≥ 3` and `x : ℝ`, prove `x ^ 2 ≥ 9` with a `calc`.

5. **Which link fails?** Where does this `calc` give an error, and why?

   ```lean
   example (a : ℕ) (h : a = 4) : a * a = 16 := by
     calc a * a = a + a := by ring
       _ = 16 := by rw [h]
   ```

6. **Substituting completely.** With `h : x = 3` and `hx : x + y = 10`, prove `y = 7` starting with `subst h`.

::::{div}
:class: afondo
7. **The triangle.** With `h : a = b` and `ha : a > 0`, prove `b > 0` in a single expression, without tactics.

8. **Reflexivity.** What type does `#check @rfl` give? Why does `Eq.refl 4` prove `2 + 2 = 4`?
::::

## Answers

1. `symm` and `exact h`; or, without tactics, `h.symm`.
2. `h1.trans h2`.
3. ```lean
   example (x y : ℝ) (h : y = x + 1) : y ^ 2 = x ^ 2 + 2 * x + 1 := by
     calc y ^ 2 = (x + 1) ^ 2 := by rw [h]
       _ = x ^ 2 + 2 * x + 1 := by ring
   ```
4. ```lean
   example (x : ℝ) (hx : x ≥ 3) : x ^ 2 ≥ 9 := by
     calc x ^ 2 = x * x := by ring
       _ ≥ 3 * 3 := by nlinarith
       _ = 9 := by norm_num
   ```
   A chain with `≥` reads from left to right, just like one with `≤`.
5. Both links fail. The first one fails because *a* · *a* = *a* + *a* isn't an identity: `ring` can't prove it (it only holds for *a* = 0 and *a* = 2). The second one fails because after `rw [h]` you're left with `4 + 4 = 16`, which is false. The correct chain goes through `4 * 4`.
6. ```lean
   example (x y : ℕ) (h : x = 3) (hx : x + y = 10) : y = 7 := by
     subst h
     omega
   ```
   After `subst h`, *x* disappears and `hx` becomes `3 + y = 10`.

::::{div}
:class: afondo
7. `h ▸ ha`.
8. `@rfl : ∀ {α : Sort u_1} {a : α}, a = a`: for any *a*, a proof of *a* = *a*. `Eq.refl 4` is a proof of `4 = 4`, and Lean accepts it for `2 + 2 = 4` because, when you calculate it, `2 + 2` is `4`: they're equal by definition.
::::
