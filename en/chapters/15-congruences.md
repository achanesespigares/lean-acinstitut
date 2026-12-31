---
title: Congruences and Fermat
subtitle: Counting with remainders, and a theorem from 1640 in one line
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

What day of the week will it be 100 days from now? You don't need to count all 100: the remainder when you divide by 7 is enough. What is the last digit of 7¹⁰⁰? You only need to look at the remainders when you divide by 10. The hours on a clock, the days of the week and last digits all work the same way: only the remainder matters.

Gauss gave this idea a name in 1801: *a* and *b* are **congruent modulo *n*** if they give the same remainder when divided by *n*. You write it *a* ≡ *b* (mod *n*). And the best part is that you can add, multiply and raise to powers working only with the remainders.

## The question

How do you write and use congruences in Lean? What does it mean to count “inside” the remainders? And how do you prove Fermat's little theorem, which settles what the previous chapter left open?

## The idea

Lean has two ways of working with remainders, and it helps to know both:

| Form | What it is | Example |
|---|---|---|
| `a ≡ b [MOD n]` | A statement about natural numbers: `a % n = b % n` | `17 ≡ 2 [MOD 5]` |
| `a ≡ b [ZMOD n]` | The same with integers | `-3 ≡ 4 [ZMOD 7]` |
| `ZMod n` | A new type: the *n* remainders, with their own addition and multiplication | `(3 : ZMod 5) * 2 = 1` |

:::{important} Fermat's little theorem
If *p* is prime and *a* isn't a multiple of *p*, then *a*ᵖ⁻¹ ≡ 1 (mod *p*). Fermat stated it in 1640 without proving it; the first published proof is Euler's, in 1736. In Mathlib it's one more theorem: `ZMod.pow_card_sub_one_eq_one`.
:::

## Building it

### 1 · Congruences

```lean
import Mathlib

example : 17 ≡ 2 [MOD 5] := by
  decide

example (a b c d n : ℕ) (h1 : a ≡ b [MOD n]) (h2 : c ≡ d [MOD n]) :
    a + c ≡ b + d [MOD n] := by
  exact h1.add h2

example (a b c d n : ℕ) (h1 : a ≡ b [MOD n]) (h2 : c ≡ d [MOD n]) :
    a * c ≡ b * d [MOD n] := by
  exact h1.mul h2
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The same remainder","etiqueta":"MOD · decide · add · mul","idea":"`a ≡ b [MOD n]` is, by definition, `a % n = b % n`. You can add and multiply congruences like equalities: that's what lets you calculate with remainders alone.","notas":{"1":"17 = 3 · 5 + 2: both give remainder 2 when divided by 5. `decide` does the calculation.","2":"`h1.add h2`: adding two congruences with the same modulus gives another congruence.","3":"`h1.mul h2`: and so does multiplying them."}},"archivo":"datos/trazas/15-congruences-1.json"}
```

- `a ≡ b [MOD n]` is nothing more than `a % n = b % n`: `#print Nat.ModEq` shows it just like that, `fun n a b => a % n = b % n`.
- With specific numbers, `decide` does the division and compares the remainders.
- You can **add** and **multiply** congruences side by side, like equalities. The theorems are called `Nat.ModEq.add` and `Nat.ModEq.mul`, and with the dot you write them `h1.add h2` and `h1.mul h2`.
- If you multiply a congruence by itself *k* times you get the one for powers: `h.pow k`. It's the tool for the next section.

### 2 · Calculating with remainders alone

:::{tip} Predict
4¹ = 4, 4² = 16, 4³ = 64… What remainder do they give when divided by 3? Why is it always the same?
:::

```lean
import Mathlib

example (n : ℕ) : 4 ^ n ≡ 1 [MOD 3] := by
  have h : 4 ≡ 1 [MOD 3] := by decide
  have h2 := h.pow n
  simpa using h2

example : 2 ^ 100 % 7 = 2 := by
  norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Swapping a number for its remainder","etiqueta":"pow · simpa · norm_num","idea":"Since 4 ≡ 1 (mod 3), any power of 4 is congruent to the same power of 1, which is 1. You can swap a number for its remainder before raising it to a power.","notas":{"1":"The starting point: 4 and 1 give the same remainder when divided by 3.","2":"`decide` checks it: 4 % 3 = 1 = 1 % 3.","3":"Raising both sides to *n*: `h2 : 4 ^ n ≡ 1 ^ n [MOD 3]`.","4":"`simpa` simplifies 1ⁿ to 1 in `h2`, and that's the goal.","5":"2¹⁰⁰ has 31 digits, but `norm_num` calculates the remainder without breaking a sweat."}},"archivo":"datos/trazas/15-congruences-2.json"}
```

- The proof of `4 ^ n ≡ 1 [MOD 3]` is the one you'd do on the board: 4 ≡ 1, so 4ⁿ ≡ 1ⁿ = 1. It holds for every *n* at once, without induction.
- `simpa using h2` simplifies the hypothesis and the goal with `simp` and checks that they match. Here all it needs is that 1ⁿ = 1.
- For a specific number, like 2¹⁰⁰ mod 7, `norm_num` does the calculation. By hand you'd do it as before: 2³ = 8 ≡ 1 (mod 7), so 2⁹⁹ = (2³)³³ ≡ 1 and 2¹⁰⁰ ≡ 2.
- `norm_num` only calculates powers with an exponent up to 256. With 2³⁴⁰ it warns you (*exponent 340 exceeds the threshold 256*) and leaves the goal untouched; there it's better to switch to `ZMod`.

### 3 · Remainders as numbers: `ZMod n`

`ZMod n` is a type with *n* elements, the remainders 0, 1, …, *n* − 1, with their own addition and their own multiplication. In `ZMod 5`, 3 · 2 = 6 = 1. In `ZMod 7`, 4 + 5 = 9 = 2. It's counting on a clock with *n* hours.

```lean
import Mathlib

example : (3 : ZMod 5) * 2 = 1 := by
  decide

example : (4 : ZMod 7) + 5 = 2 := by
  decide

example : (3 : ZMod 6) * 2 = 0 := by
  decide
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The clock with n hours","etiqueta":"ZMod · decide","idea":"In `ZMod n` each number is its remainder. Addition and multiplication wrap around when they reach *n*. With *n* prime, everything that isn't 0 has an inverse; with *n* composite, not everything does.","notas":{"1":"3 · 2 = 6, which on the 5-hour clock is 1: 2 is the inverse of 3.","2":"4 + 5 = 9, and 9 − 7 = 2.","3":"3 · 2 = 6 = 0 in `ZMod 6`: two numbers that aren't 0 multiply to 0."}},"archivo":"datos/trazas/15-congruences-3.json"}
```

- `(3 : ZMod 5)` is the remainder 3 on the 5-hour clock. `#eval (17 : ZMod 5)` gives `2`: Lean reduces the number to its remainder.
- In `ZMod 5`, 3 · 2 = 1: 2 is the **inverse** of 3, and dividing by 3 is multiplying by 2. `#eval (3 : ZMod 7)⁻¹` gives `5`, because 3 · 5 = 15 = 1 in `ZMod 7`.
- In `ZMod 6`, on the other hand, 3 · 2 = 0 without either of them being 0. There you can't divide by 2 or by 3. That's why theorems about remainders often require the modulus to be **prime**: with *p* prime, `ZMod p` is a field, like ℚ or ℝ.
- Inside `ZMod n`, congruences become equalities, and you can use `ring`, `rw` and everything from the previous chapters.

### 4 · Fermat's little theorem

In `ZMod 7`, 3⁶ = 729 = 104 · 7 + 1 = 1. It's no coincidence: in `ZMod p`, with *p* prime, *a*ᵖ⁻¹ = 1 for every *a* ≠ 0.

```lean
import Mathlib

example : (3 : ZMod 7) ^ 6 = 1 := by
  decide

example (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a ^ (p - 1) = 1 := by
  exact ZMod.pow_card_sub_one_eq_one ha

example (a : ℤ) (h : IsCoprime a 7) : a ^ 6 ≡ 1 [ZMOD 7] := by
  exact Int.ModEq.pow_card_sub_one_eq_one (by norm_num) h
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"aᵖ⁻¹ = 1","etiqueta":"Fermat · ZMod · ZMOD","idea":"The specific case is calculated with `decide`; the general one is a theorem from Mathlib. `[Fact p.Prime]` is how you tell Lean, once and for all, that *p* is prime.","notas":{"1":"One case: 3⁶ = 729, and 729 = 104 · 7 + 1.","2":"The theorem, for every prime *p* and every *a* ≠ 0 in `ZMod p`.","3":"The version with integers: if *a* and 7 have no common factors, *a*⁶ ≡ 1 (mod 7).","4":"`norm_num` checks that 7 is prime, which the theorem requires."}},"archivo":"datos/trazas/15-congruences-4.json"}
```

- `[Fact p.Prime]`, in brackets, is a special hypothesis: Lean looks for it on its own every time a theorem needs it. That's how `ZMod.pow_card_sub_one_eq_one` knows that *p* is prime without us handing it the proof.
- The version with integers, `Int.ModEq.pow_card_sub_one_eq_one`, asks for two things: that *p* is prime (`by norm_num` checks it for 7) and that *a* and *p* are coprime (`IsCoprime a 7`).
- There's another version, without the condition *a* ≠ 0: `ZMod.pow_card` says that *x*ᵖ = *x* for every *x* in `ZMod p`. It's the one that settles what the previous chapter left open.
- `#check @ZMod.pow_card` → `∀ {p : ℕ} [inst : Fact (Nat.Prime p)] (x : ZMod p), x ^ p = x`.

::::{div}
:class: afondo
### 5 · What was still missing: (*a* + *b*)⁵ = *a*⁵ + *b*⁵

In Chapter 14, `ring` couldn't handle (*a* + *b*)⁵ = *a*⁵ + *b*⁵ in `ZMod 5`: it left the coefficients 5 and 10, which are equal to 0 there. With Fermat it takes one line: the three terms have the form *x*⁵, and *x*⁵ = *x*.

```lean
import Mathlib

example (a b : ZMod 5) : (a + b) ^ 5 = a ^ 5 + b ^ 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The freshman's dream, modulo p","etiqueta":"in depth · Fact · pow_card","idea":"In `ZMod 5`, *x*⁵ = *x* for every *x*. Apply it three times and the goal becomes *a* + *b* = *a* + *b*. The statement is the “freshman's dream” (*a* + *b*)ᵖ = *a*ᵖ + *b*ᵖ, which is true modulo a prime.","notas":{"1":"First, that 5 is prime, in the form the theorems about `ZMod` ask for: a `Fact`.","2":"`norm_num` checks it.","3":"Three times *x*⁵ = *x*: (*a* + *b*)⁵ becomes *a* + *b*, *a*⁵ becomes *a* and *b*⁵ becomes *b*. That leaves *a* + *b* = *a* + *b*, and `rw` closes it."}},"archivo":"datos/trazas/15-congruences-5.json"}
```

`have : Fact (Nat.Prime 5) := ⟨by norm_num⟩` puts into the context the fact that 5 is prime, in the `Fact` wrapper that the theorems about `ZMod` look for. From then on, you can use `ZMod.pow_card` with *p* = 5.

The first rewrite changes the first fifth power it finds, (*a* + *b*)⁵, to *a* + *b*; the other two take care of *a*⁵ and *b*⁵. The goal becomes *a* + *b* = *a* + *b*, and `rw` closes it with `rfl`.

There's another proof, by brute force: `∀ a b : ZMod 5, (a + b) ^ 5 = a ^ 5 + b ^ 5` works with `decide`, which tries all 25 pairs. It works for 5, but it doesn't say why it's true, and it doesn't cover every prime. With the `pow_card` proof you can change 5 to 7 and it still works.

And why is it true, deep down? When you expand (*a* + *b*)ᵖ, all the coefficients in the middle, the binomial coefficients C(*p*, *k*) with 0 < *k* < *p*, are multiples of *p* when *p* is prime. For *p* = 5: 5, 10, 10, 5. They're exactly the ones `ring` left in the previous chapter.
::::

:::{admonition} The same idea in three languages
:class: seealso
2¹⁰⁰ mod 7 = 2 (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
example : 2 ^ 100 % 7 = 2 := by
  norm_num
```

```coq
(* Rocq (Coq) *)
Require Import ZArith.
Open Scope Z_scope.
Lemma remainder : 2 ^ 100 mod 7 = 2.
Proof.
  reflexivity.
Qed.
```

```isabelle
(* Isabelle *)
lemma remainder: "(2::nat) ^ 100 mod 7 = 2"
  by simp
```

All three do the whole calculation: they work out 2¹⁰⁰ (31 digits) and divide it by 7. In Rocq `reflexivity` is enough, because the integers `Z` are in binary and the calculation is fast; in Isabelle, `simp` evaluates the expression. In Lean we use `norm_num`, which has a limit: with exponents greater than 256 it doesn't calculate, and it's better to switch to `ZMod`.
:::

## Connections

- Division with a remainder comes from Chapter 1 (`7 % 2 = 1`), and divisibility from Chapter 12: *a* ≡ *b* (mod *n*) is equivalent to *n* ∣ *a* − *b*.
- What Chapter 14 left open (`ring` in `ZMod 5`) is settled here with `ZMod.pow_card`.
- `ZMod p` with *p* prime is a field: what we did in Chapter 14 with `field_simp` works there too.
- The project in Chapter 27, RSA proved, relies on Fermat (and on its generalization, Euler's theorem) to prove that decrypting undoes encrypting.

## What is still missing

`ZMod 5` is a set of five elements. The even numbers, the primes, the multiples of 3, the solutions of an equation: they're all sets. How do you write “the set of even numbers” in Lean? What is an element, a union, an intersection? And how do you prove that two sets are equal? Part IV starts with **Sets**.

## Exercises

1. **Remainders.** Prove `23 ≡ 2 [MOD 7]`.

2. **A power.** Prove `3 ^ 4 ≡ 1 [MOD 5]`. Is it a case of Fermat?

3. **The inverse.** Which number *x* in `ZMod 7` satisfies 3 · *x* = 1? Check it with `decide`.

4. **The last digit.** What is the last digit of 7¹⁰⁰? Prove it with `norm_num` by writing `7 ^ 100 % 10 = …`.

5. **Casting out nines.** Prove `10 ^ n ≡ 1 [MOD 9]` for every *n*, as in section 2. Why does this explain that a number and the sum of its digits give the same remainder when divided by 9?

6. **No prime, no Fermat.** Check with `decide` that `(5 : ZMod 6) ^ 5 ≠ 1`. Which hypothesis of the theorem fails?

::::{div}
:class: afondo
7. **A false prime.** Check that `(2 : ZMod 341) ^ 340 = 1` with `decide`, and that `¬ Nat.Prime 341` with `norm_num`. What does this say about the converse of Fermat?

8. **With 7.** Prove `(a + b) ^ 7 = a ^ 7 + b ^ 7` in `ZMod 7` by adapting the proof from section 5.
::::

## Answers

1. `decide`: 23 = 3 · 7 + 2.
2. `decide`: 3⁴ = 81 = 16 · 5 + 1. Yes: it's Fermat with *p* = 5 and *a* = 3, because 3⁵⁻¹ = 3⁴.
3. *x* = 5: `example : (3 : ZMod 7) * 5 = 1 := by decide` (3 · 5 = 15 = 2 · 7 + 1). `#eval (3 : ZMod 7)⁻¹` also gives `5`.
4. It's 1: `example : 7 ^ 100 % 10 = 1 := by norm_num`. By hand: 7⁴ = 2401 ≡ 1 (mod 10), and 100 = 4 · 25.
5. ```lean
   example (n : ℕ) : 10 ^ n ≡ 1 [MOD 9] := by
     have h : 10 ≡ 1 [MOD 9] := by decide
     simpa using h.pow n
   ```
   A number is Σ *cₖ* · 10ᵏ, where the *cₖ* are its digits. Since each 10ᵏ ≡ 1, the number is congruent to Σ *cₖ*, the sum of its digits.
6. `example : (5 : ZMod 6) ^ 5 ≠ 1 := by decide`. The hypothesis that fails is that the modulus is prime: 6 = 2 · 3. (In `ZMod 6`, 5 = −1, and (−1)⁵ = −1 = 5.)

::::{div}
:class: afondo
7. Both work. 341 = 11 · 31 isn't prime and yet 2³⁴⁰ ≡ 1 (mod 341): the converse of Fermat is false. *a*ⁿ⁻¹ ≡ 1 (mod *n*) doesn't guarantee that *n* is prime; the composite numbers that pass this test are called **pseudoprimes** (341 is the smallest in base 2).
8. ```lean
   example (a b : ZMod 7) : (a + b) ^ 7 = a ^ 7 + b ^ 7 := by
     have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
     rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card]
   ```
::::
