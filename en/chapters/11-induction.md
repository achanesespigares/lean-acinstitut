---
title: Induction
subtitle: The domino effect, or how to prove something for every natural number
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

In Chapter 3 we left a theorem covered up with `sorry`: 2 · (1 + 2 + ⋯ + *n*) = *n*(*n* + 1). For *n* = 3 it's easy to check (2 · 6 = 3 · 4), and for *n* = 100 too, with some patience. But what about **every** *n*?

With `intro n`, *n* is an arbitrary natural number, and no calculation works for all of them at once. You need a different idea, the one behind **dominoes**:

- If the first domino falls,
- and each domino, as it falls, knocks over the next one,
- then they all fall.

That's **induction**. You prove the case *n* = 0 (the first domino). Then you prove that, if it holds for some *k*, it also holds for *k* + 1 (each domino knocks over the next). And with that, it holds for every natural number.

## The question

How do you do an induction in Lean? What goals are left, and what is this “induction hypothesis” in the panel? And can you use it for inequalities and for sums with Σ?

## The idea

`induction n` turns a goal about *n* into **two goals**:

| Case | It's called | What you have to prove | What you have |
|---|---|---|---|
| Base | `zero` | the statement for *n* = 0 | nothing new |
| Step | `succ` | the statement for *k* + 1 | the statement for *k*: the **induction hypothesis** |

You work on each case with `case`, as in Chapter 4, which also gives names to what the case comes with: `case succ k ih =>` calls the number `k` and the induction hypothesis `ih` (its initials).

:::{important} The induction hypothesis isn't cheating
In the step you don't assume what you want to prove. You assume the statement for one particular *k* and prove it for *k* + 1. The trick in the step is always the same: write the *k* + 1 part so that the *k* part appears, and then use `ih`.
:::

## Building it

### 1 · Your first induction

In Chapter 3, `rfl` couldn't handle 0 + *n* = *n*: Lean's addition looks at the second number, and with an arbitrary *n* it doesn't know what to do. By induction it works.

:::{tip} Predict
After `induction n`, how many goals will there be? What will the one in the `succ` case say?
:::

```lean
import Mathlib

theorem zero_plus (n : ℕ) : 0 + n = n := by
  induction n
  case zero => rfl
  case succ k ih => rw [Nat.add_succ, ih]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Base and step","etiqueta":"induction · zero · succ · ih","idea":"`induction n` splits the goal in two: the base case, with *n* = 0, and the step, which has the same statement for the previous number as a hypothesis.","notas":{"1":"In `succ`, Lean hasn't given names yet: `n✝` is the number and `a✝` the induction hypothesis (the dagger from Chapter 4).","2":"Base: 0 + 0 = 0, by calculating.","3":"`case succ k ih` gives names: `k` and `ih : 0 + k = k`. `Nat.add_succ` moves the + 1 outside: 0 + (*k* + 1) = (0 + *k*) + 1. There's the *k* part, and `ih` changes it to *k*."}},"archivo":"datos/trazas/11-induction-1.json"}
```

- After `induction n`, the panel has two goals. The one in the `zero` case is `0 + 0 = 0`. The one in the `succ` case is `0 + (n✝ + 1) = n✝ + 1`, with the hypothesis `0 + n✝ = n✝`.
- The names with a dagger are the ones Lean makes up when you don't give any. `case succ k ih =>` changes them to `k` and `ih`, which you can type.
- The step is the usual trick: making the *k* part appear. `Nat.add_succ` says that *a* + (*b* + 1) = (*a* + *b*) + 1, so 0 + (*k* + 1) becomes (0 + *k*) + 1, and there `ih` changes 0 + *k* to *k*.

### 2 · The unfinished theorem

Now we can do it: the `sorry` from Chapter 3.

```lean
import Mathlib

def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem sumTo_formula (n : ℕ) : 2 * sumTo n = n * (n + 1) := by
  induction n
  case zero => rfl
  case succ k ih =>
    rw [sumTo, mul_add, ih]
    ring

#print axioms sumTo_formula
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"1 + 2 + ⋯ + n, for every n","etiqueta":"induction · rw [sumTo] · ring","idea":"The step opens up `sumTo (k + 1)` with its definition, `(k + 1) + sumTo k`. That makes `sumTo k` appear, and the induction hypothesis says what it is.","notas":{"1":"In the step, the hypothesis is the formula for the previous number.","2":"Base: 2 · 0 = 0 · 1, by calculating.","3":"Three rewrites: `sumTo` opens up the definition, `mul_add` distributes the 2, and `ih` changes `2 * sumTo k` to `k * (k + 1)`. What's left is algebra.","4":"`ring` checks that 2(*k* + 1) + *k*(*k* + 1) = (*k* + 1)(*k* + 2)."}},"archivo":"datos/trazas/11-induction-2.json"}
```

- `rw [sumTo]` uses the definition: `sumTo (k + 1)` becomes `(k + 1) + sumTo k`. It's the second rule of `sumTo`, written in Chapter 2.
- `mul_add` distributes the 2: 2 · ((*k* + 1) + `sumTo k`) = 2(*k* + 1) + 2 · `sumTo k`. That makes `2 * sumTo k` appear, which is exactly the left side of `ih`.
- After `rw [ih]`, there's no `sumTo` left in the goal: it's 2(*k* + 1) + *k*(*k* + 1) = (*k* + 1)(*k* + 2), and `ring` checks it.
- `#print axioms sumTo_formula` answers `[propext]`. In Chapter 3, `sorryAx` was on the list for the theorem that used it. There's nothing covered up anymore.

### 3 · Induction with inequalities

Does 2*ⁿ* grow faster than *n*? By induction: *n* + 1 ≤ 2*ⁿ* for every *n*.

```lean
import Mathlib

theorem two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n
  case zero => norm_num
  case succ k ih =>
    rw [pow_succ]
    omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"One domino knocks over the next","etiqueta":"induction · pow_succ · omega","idea":"If *k* + 1 ≤ 2ᵏ, then *k* + 2 ≤ 2ᵏ · 2: doubling the inequality is enough. `pow_succ` writes 2ᵏ⁺¹ as 2ᵏ · 2 so that you can see it.","notas":{"2":"Base: 0 + 1 ≤ 2⁰ = 1.","3":"`pow_succ` says that *a*ⁿ⁺¹ = *a*ⁿ · *a*. The goal becomes `k + 1 + 1 ≤ 2 ^ k * 2`.","4":"With `ih : k + 1 ≤ 2 ^ k`, `omega` sees that *k* + 2 ≤ 2(*k* + 1) ≤ 2 · 2ᵏ. It treats 2ᵏ as an unknown number."}},"archivo":"datos/trazas/11-induction-3.json"}
```

- `pow_succ` writes the next power in terms of the previous one: 2*ᵏ*⁺¹ = 2*ᵏ* · 2. That makes 2*ᵏ* appear, which is what `ih` is about.
- `omega` knows nothing about powers, but it doesn't need to: it treats `2 ^ k` as an unknown number, say *P*. With *k* + 1 ≤ *P*, it sees that *k* + 2 ≤ 2*P*.
- Without `ih`, `omega` couldn't do it: nothing follows from the goal alone. The induction hypothesis is the previous domino pushing.

### 4 · Sums with Σ

Mathlib writes sums with Σ: `∑ i ∈ range n, f i` is *f*(0) + *f*(1) + ⋯ + *f*(*n* − 1). With that, a classic: the sum of the first *n* odd numbers is *n*².

```lean
import Mathlib

open Finset in
theorem odds (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n
  case zero => simp
  case succ k ih =>
    rw [sum_range_succ, ih]
    ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"1 + 3 + 5 + ⋯ = n²","etiqueta":"∑ · sum_range_succ · ring","idea":"`sum_range_succ` splits off the last term of the sum: what's left is the sum up to *k*, and that's the one the induction hypothesis is about.","notas":{"2":"Base: the sum of no terms is 0, and 0² = 0.","3":"`sum_range_succ` splits the sum up to *k* + 1 into the sum up to *k* plus the term 2*k* + 1. With `ih`, that leaves *k*² + (2*k* + 1).","4":"And *k*² + 2*k* + 1 = (*k* + 1)²."}},"archivo":"datos/trazas/11-induction-4.json"}
```

- `range n` is the set {0, 1, …, *n* − 1}, and `∑ i ∈ range n, (2 * i + 1)` adds up 2*i* + 1 for those *i*: 1 + 3 + 5 + ⋯ + (2*n* − 1).
- `sum_range_succ` is the key theorem in these inductions: the sum up to *k* + 1 is the sum up to *k* plus the last term. It's “making the *k* part appear” for sums.
- `open Finset in` lets you write `range` and `sum_range_succ` without the prefix `Finset.`.
- In the base case, `simp` knows that the sum of zero terms is 0.

::::{div}
:class: afondo
### 5 · What induction is to Lean

In Lean, induction isn't a separate axiom: it comes from the way the natural numbers are defined.

```lean
import Mathlib

theorem zero_plus (n : ℕ) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]

#print Nat
#check @Nat.rec
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The natural numbers are built up from zero","etiqueta":"in depth · with · Nat.rec","idea":"This is the most common way to write an induction: with `with` and one `|` branch for each case. Below it, `#print Nat` shows why there are exactly two cases.","notas":{"2":"The `zero` branch.","3":"The `succ` branch, with its names given in the branch itself."}},"archivo":"datos/trazas/11-induction-5.json"}
```

The form `induction n with` followed by `| zero => …` and `| succ k ih => …` is the one you'll see in almost all Lean and Mathlib code. It does the same as `induction n` with two `case`s: each branch works on one case and names what it comes with.

`#print Nat` explains why there are exactly two cases. `Nat` is an **inductive** type with two constructors:

- `Nat.zero : ℕ`, zero;
- `Nat.succ : ℕ → ℕ`, the number after a given one (its *successor*).

Every natural number is `zero`, or `succ` of another natural number: 3 is `succ (succ (succ zero))`. There's no other way to make one.

That gives the induction principle, which Lean generates by itself when it defines `Nat`. `#check @Nat.rec` shows it: given a proof for `Nat.zero`, and a way to go from `n` to `n.succ`, you have a proof for any `t`. It's the dominoes, written as a type. `induction` is a tactic that sets up the two goals and, at the end, uses `Nat.rec`.

That's why the definitions by cases in Chapter 2, such as `sumTo` or `fac`, have one case for 0 and another for *n* + 1: they're the two constructors. And that's why inductions on them fit so well: each case of the induction opens up one case of the definition.
::::

:::{admonition} The same idea in three languages
:class: seealso
2 · (1 + 2 + ⋯ + *n*) = *n*(*n* + 1), by induction (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
theorem sumTo_formula (n : ℕ) : 2 * sumTo n = n * (n + 1) := by
  induction n
  case zero => rfl
  case succ k ih =>
    rw [sumTo, mul_add, ih]
    ring
```

```coq
(* Rocq (Coq): induction ... as [| k ih] names the two cases *)
Require Import Arith.
Fixpoint sumTo (n : nat) : nat :=
  match n with
  | 0 => 0
  | S m => S m + sumTo m
  end.
Theorem sumTo_formula : forall n, 2 * sumTo n = n * (n + 1).
Proof.
  induction n as [| k ih].
  - reflexivity.
  - cbn [sumTo].
    rewrite Nat.mul_add_distr_l, ih.
    ring.
Qed.
```

```isabelle
(* Isabelle: induction and auto, which does the rest *)
fun sumTo :: "nat => nat" where
  "sumTo 0 = 0"
| "sumTo (Suc n) = Suc n + sumTo n"

lemma sumTo_formula: "2 * sumTo n = n * (n + 1)"
  apply (induction n)
  apply auto
  done
```

All three do the same induction on the same definition of the natural numbers: zero and the next one (`0` and `S` in Rocq, `0` and `Suc` in Isabelle). In Rocq, `induction n as [| k ih]` names the two cases in one go, and in the step the panel shows `ih : 2 * sumTo k = k * (k + 1)`. Isabelle shows the two subgoals, `2 * sumTo 0 = 0 * (0 + 1)` and `⋀n. 2 * sumTo n = n * (n + 1) ⟹ 2 * sumTo (Suc n) = …`, and `auto` closes both with no further hints: it opens up `sumTo`, uses the hypothesis and does the algebra.
:::

## Connections

- The `sorry` from Chapter 3 is now closed, and `#print axioms` confirms it.
- The definitions by cases of Chapter 2 and induction are two sides of the same coin: the natural numbers are built up from zero with “the next one”.
- `case` and the names with a dagger are the ones from Chapter 4.
- `sum_range_succ` will be back in the sequences of Part IV, and induction in Chapters 12 (divisibility) and 15 (congruences).

## What is still missing

With induction you prove formulas for every *n*. But many properties of the natural numbers are about divisors: “*n*³ − *n* is a multiple of 6”, “there are infinitely many primes”, “every number can be factored into primes”. How does Lean say “*a* divides *b*”? And how do you work with primes? We'll see it in **Divisibility and primes**.

## Exercises

1. **The other zero.** Prove `0 * n = 0` by induction. You can use `Nat.mul_succ`: *a* · (*b* + 1) = *a* · *b* + *a*.

2. **Gauss with Σ.** Prove `2 * ∑ i ∈ range (n + 1), i = n * (n + 1)`.

3. **Powers of two.** Prove `∑ i ∈ range n, 2 ^ i + 1 = 2 ^ n`: 1 + 2 + 4 + ⋯ + 2*ⁿ*⁻¹ + 1 = 2*ⁿ*.

4. **The factorial is never zero.** With `fac` from Chapter 2 (`fac 0 = 1`, `fac (n + 1) = (n + 1) * fac n`), prove `0 < fac n`.

5. **Without the previous domino.** In the proof of `two_pow`, write `clear ih` before `omega`: it deletes the induction hypothesis. What happens?

6. **Reading the step.** In the proof of `odds`, what does `ih` say and what is the goal in the `succ` case, before you rewrite anything?

::::{div}
:class: afondo
7. **With branches.** Rewrite the proof from Exercise 1 with `induction n with` and two `|` branches.

8. **The number 3.** According to `#print Nat`, how do you write the number 3 using only `Nat.zero` and `Nat.succ`? Which case of the induction does it belong to?
::::

## Answers

1. ```lean
   theorem zero_times (n : ℕ) : 0 * n = 0 := by
     induction n
     case zero => rfl
     case succ k ih => rw [Nat.mul_succ, ih]
   ```
   `Nat.mul_succ` turns 0 · (*k* + 1) into 0 · *k* + 0, `ih` changes 0 · *k* to 0, and that leaves 0 + 0 = 0, which `rw` closes with `rfl`.
2. ```lean
   open Finset in
   theorem gauss (n : ℕ) : 2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
     induction n
     case zero => simp
     case succ k ih =>
       rw [sum_range_succ, mul_add, ih]
       ring
   ```
3. ```lean
   open Finset in
   theorem geo (n : ℕ) : ∑ i ∈ range n, 2 ^ i + 1 = 2 ^ n := by
     induction n
     case zero => simp
     case succ k ih =>
       rw [sum_range_succ, pow_succ]
       omega
   ```
   After the rewrites, the goal is *S* + 2*ᵏ* + 1 = 2*ᵏ* · 2, with `ih` : *S* + 1 = 2*ᵏ*. `omega` treats *S* and 2*ᵏ* as unknowns and sees it.
4. ```lean
   theorem fac_pos (n : ℕ) : 0 < fac n := by
     induction n
     case zero => decide
     case succ k ih =>
       rw [fac]
       positivity
   ```
   `positivity` proves that something is positive by looking at its form: (*k* + 1) is positive, and so is `fac k`, by `ih`.
5. `omega` fails: *could not prove the goal*. Without `ih`, the goal *k* + 2 ≤ 2*ᵏ* · 2 doesn't follow from anything (as far as `omega` is concerned, 2*ᵏ* could be 0). The induction hypothesis is essential.
6. `ih : ∑ i ∈ range k, (2 * i + 1) = k ^ 2`, and the goal is `∑ i ∈ range (k + 1), (2 * i + 1) = (k + 1) ^ 2`.

::::{div}
:class: afondo
7. ```lean
   theorem zero_times' (n : ℕ) : 0 * n = 0 := by
     induction n with
     | zero => rfl
     | succ k ih => rw [Nat.mul_succ, ih]
   ```
8. `Nat.succ (Nat.succ (Nat.succ Nat.zero))`. It's `succ` of something, so it belongs to the `succ` case, with *k* = 2. In turn, 2 is `succ` of 1, and 1 is `succ` of 0: the induction goes down domino by domino to the `zero` case.
::::
