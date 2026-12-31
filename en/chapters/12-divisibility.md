---
title: Divisibility and primes
subtitle: “a divides b” is a “there exists”, and there are infinitely many primes
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

The arithmetic of the natural numbers revolves around one question: who divides whom? 3 divides 12, 7 divides 91, 5 doesn't divide 12. That question is how you define multiples, the greatest common divisor and **primes**, the numbers divisible only by 1 and themselves.

In school, you check “3 divides 12” by doing the division. To prove general things, such as “if 3 divides *a* and *b*, it divides *a* + *b*”, you need another way of looking at it: 3 divides 12 because there **exists** a number, 4, such that 12 = 3 · 4.

## The question

How does Lean write “*a* divides *b*”? How do you prove it and how do you use it? What does Mathlib know about primes? And can Euclid's proof that there are infinitely many primes be written in Lean?

## The idea

`a ∣ b` reads “*a* divides *b*”, and internally it's a “there exists”: **there exists *c* such that *b* = *a* · *c***. So you handle it with the tools from Chapter 9:

- To **prove** `a ∣ b`, you give the quotient with `use c`, and you're left with checking `b = a * c`.
- To **use** `h : a ∣ b`, you get the quotient out with `obtain ⟨c, hc⟩ := h`, and you have `hc : b = a * c`.

:::{important} The divides bar isn't the one on your keyboard
The symbol `∣` for “divides” isn't the vertical bar `|` on your keyboard: it's a different character, which you type as `\|` or `\mid`. If you write `3 | 12` with the normal bar, Lean doesn't understand it.
:::

Mathlib also has the usual theorems, each with its name: `dvd_add` (if *a* divides *b* and *c*, it divides *b* + *c*), `dvd_mul_right` (*a* divides *a* · *b*), `dvd_trans`… In the names, `dvd` stands for *divides*.

## Building it

### 1 · What it means to divide

:::{tip} Predict
To prove `3 ∣ 12` with `use`, what number do you have to give?
:::

```lean
import Mathlib

example : (3 : ℕ) ∣ 12 := by
  use 4

example (a b c : ℕ) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  use x * y
  rw [hy, hx]
  ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"“Divides” means there is a quotient","etiqueta":"∣ · use · obtain","idea":"`a ∣ b` is “there exists *c* with *b* = *a* · *c*”. You prove it by giving the quotient, and you use it by getting the quotient out with `obtain`.","notas":{"1":"With quotient 4 that leaves `12 = 3 * 4`, which `use` checks by calculating.","2":"From `a ∣ b` you get a quotient: `hx : b = a * x`.","3":"From `b ∣ c`, another one: `hy : c = b * y`.","4":"The quotient of *c* divided by *a* will be *x* · *y*.","5":"We replace *c* and then *b* with their values.","6":"(*a* · *x*) · *y* = *a* · (*x* · *y*): associative property."}},"archivo":"datos/trazas/12-divisibility-1.json"}
```

- `(3 : ℕ) ∣ 12` has the type annotation because `∣` works for many types of numbers, and you have to say which ones you mean.
- After `obtain ⟨x, hx⟩ := h1`, the panel shows `hx : b = a * x`. The order matters: Mathlib writes the divisor first, *a* · *x*.
- The transitivity of divisibility (if *a* ∣ *b* and *b* ∣ *c*, then *a* ∣ *c*) comes from multiplying the quotients: *c* = *b* · *y* = *a* · (*x* · *y*).

### 2 · Properties with a name

With `obtain`, `use` and `ring` you can prove many properties of divisibility. But the most common ones are already in Mathlib, and they fit together like building blocks.

```lean
import Mathlib

example (a b : ℕ) (ha : 3 ∣ a) (hb : 3 ∣ b) : 3 ∣ a + 2 * b := by
  apply dvd_add ha
  exact dvd_mul_of_dvd_right hb 2
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"If it divides both terms, it divides the sum","etiqueta":"dvd_add · dvd_mul_of_dvd_right","idea":"`dvd_add` splits “3 divides a sum” into “3 divides each term”. The first one is `ha`; the second, `2 * b`, comes from `hb`.","notas":{"1":"`dvd_add ha` needs one more proof, that 3 divides `2 * b`: that one is left as the goal.","2":"If 3 divides *b*, it divides 2 · *b*: that's `dvd_mul_of_dvd_right hb 2`."}},"archivo":"datos/trazas/12-divisibility-2.json"}
```

- `dvd_add : a ∣ b → a ∣ c → a ∣ b + c`. With `apply dvd_add ha`, the first term is settled by `ha`, and the goal becomes the second one.
- `dvd_mul_of_dvd_right hb 2` says that, if 3 ∣ *b*, then 3 ∣ 2 · *b*. You can read the name: “it divides the product, because it divides the factor on the right”.
- Mathlib's names are long, but you can guess them. And if you can't, `exact?` searches for a theorem that closes the goal: we'll see it in Chapter 20.

### 3 · Induction and divisibility

Is *n*³ + 2*n* always a multiple of 3? For *n* = 1 it's 3, for *n* = 2 it's 12, and for *n* = 3 it's 33. Induction proves it for all of them.

```lean
import Mathlib

theorem three_divides (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  induction n
  case zero => simp
  case succ k ih =>
    have h : (k + 1) ^ 3 + 2 * (k + 1) = (k ^ 3 + 2 * k) + 3 * (k ^ 2 + k + 1) := by ring
    rw [h]
    exact dvd_add ih (dvd_mul_right 3 _)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"n³ + 2n is a multiple of 3","etiqueta":"induction · have · dvd_add","idea":"In the step, you write the expression for *k* + 1 as the one for *k* plus a multiple of 3. `ih` covers the *k* part, and the rest is plainly a multiple of 3.","notas":{"2":"Base: 0³ + 2 · 0 = 0, and 3 divides 0.","3":"The key: (*k* + 1)³ + 2(*k* + 1) is the *k* part plus 3(*k*² + *k* + 1). `have` writes it down…","4":"…and `ring` checks it.","5":"We change the goal to that form.","6":"3 divides the *k* part (`ih`) and 3 · (anything) (`dvd_mul_right`): it divides the sum."}},"archivo":"datos/trazas/12-divisibility-3.json"}
```

- The base case works with `simp`: 0³ + 2 · 0 = 0, and every number divides 0.
- The step is the “making the *k* part appear” of Chapter 11, here with algebra: (*k* + 1)³ + 2(*k* + 1) = (*k*³ + 2*k*) + 3(*k*² + *k* + 1). You write it down with `have` and check it with `ring`.
- With that form, `dvd_add ih (dvd_mul_right 3 _)` closes it: 3 divides the first term by `ih`, and the second because it's 3 times something. The underscore lets Lean fill in that “something”.

### 4 · Primes

```lean
import Mathlib

example : Nat.Prime 97 := by norm_num
example : ¬ Nat.Prime 91 := by norm_num

#eval Nat.primeFactorsList 360
#eval Nat.gcd 84 120
#check Nat.prime_def
#check Nat.exists_infinite_primes
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"What Mathlib knows about primes","etiqueta":"Nat.Prime · norm_num · factors","idea":"`norm_num` decides whether a specific number is prime. Mathlib can factor numbers and calculate the greatest common divisor, and it knows that there are infinitely many primes.","notas":{"1":"97 is prime: `norm_num` tries the possible divisors.","2":"91 = 7 · 13 isn't."}},"archivo":"datos/trazas/12-divisibility-4.json"}
```

- `Nat.Prime 97` is proved with `norm_num`, which checks that it has no divisors other than 1 and 97. With `¬ Nat.Prime 91`, it finds the 7.
- `#eval Nat.primeFactorsList 360` gives `[2, 2, 2, 3, 3, 5]`: 360 = 2³ · 3² · 5. `#eval Nat.gcd 84 120` gives `12`, the greatest common divisor.
- `Nat.prime_def` is the definition you learned in school: *p* is prime if *p* ≥ 2 and its only divisors are 1 and *p*.
- `Nat.exists_infinite_primes` is Euclid's theorem: for every *n*, there exists a prime *p* ≥ *n*. In other words, there is no largest prime.

::::{div}
:class: afondo
### 5 · Euclid's proof

Euclid proved more than 2300 years ago that there are infinitely many primes. The idea, in a modern version: given *n*, the number *n*! + 1 has some prime factor *p*. If *p* were ≤ *n*, it would divide *n*! (which is 1 · 2 ⋯ *n*) and *n*! + 1, and therefore their difference, 1. Impossible. So *p* > *n*.

```lean
import Mathlib

theorem infinitely_many (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := by
  set p := (n.factorial + 1).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by have := Nat.factorial_pos n; omega)
  refine ⟨p, ?_, hp⟩
  by_contra h
  push Not at h
  have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos h.le
  have h2 : p ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"There is no largest prime","etiqueta":"in depth · Euclid · minFac · by_contra","idea":"*p* is the smallest prime factor of *n*! + 1. If we had *p* < *n*, it would divide *n*! and *n*! + 1, and therefore 1, which is impossible.","notas":{"1":"`set` gives a name to *p*, the smallest divisor of *n*! + 1 other than 1 (`minFac`).","2":"*p* is prime, because *n*! + 1 ≠ 1. That condition is proved inside the parentheses…","3":"…with *n*! > 0…","4":"…and `omega`.","5":"We propose *p* as the prime we're looking for; we already know it's prime, so only *n* ≤ *p* is left to prove.","6":"Proof by contradiction: suppose not.","7":"That is, *p* < *n*.","8":"Then *p* divides *n*! = 1 · 2 ⋯ *n*, because it's one of the factors.","9":"And *p* divides *n*! + 1, because *p* is its smallest divisor other than 1.","10":"If it divides *n*! and *n*! + 1, it divides 1.","11":"But a prime is greater than 1, and only 1 divides 1: contradiction."}},"archivo":"datos/trazas/12-divisibility-5.json"}
```

Each line of the proof is a sentence of Euclid's argument:

- `set p := …` gives a name to the candidate prime: `minFac` (*min factor*) is the smallest divisor of a number, leaving out 1. If the number is greater than 1, that divisor is always prime: that's `Nat.minFac_prime`.
- `refine ⟨p, ?_, hp⟩` proposes *p* as the witness of the “there exists” and leaves what's missing as the goal, `n ≤ p`. It's a `use` that leaves holes (`?_`) on purpose.
- `by_contra` and `push Not` turn the goal into a proof by contradiction with `h : p < n`.
- `Nat.dvd_factorial`: a number between 1 and *n* divides *n*!. `Nat.dvd_add_right`: if *p* divides *a*, then *p* divides *a* + *b* exactly when it divides *b*. With *b* = 1, you get `p ∣ 1`.
- `hp.one_lt` says that *p* > 1, and `Nat.dvd_one` says that only 1 divides 1. Together they give the contradiction.

Mathlib proves `Nat.exists_infinite_primes` in just this way. The 2300-year-old proof fits in ten lines, and Lean checks every one of them.
::::

:::{admonition} The same idea in three languages
:class: seealso
If *a* divides *b* and *b* divides *c*, then *a* divides *c* (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: a ∣ b is ∃ c, b = a * c
example (a b c : ℕ) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  use x * y
  rw [hy, hx]
  ring
```

```coq
(* Rocq (Coq): Nat.divide a b is exists z, b = z * a *)
Require Import Arith.
Theorem divide_trans : forall a b c : nat,
  Nat.divide a b -> Nat.divide b c -> Nat.divide a c.
Proof.
  intros a b c [x hx] [y hy].
  exists (y * x).
  rewrite hy, hx.
  ring.
Qed.
```

```isabelle
(* Isabelle: dvdE to use it, dvdI to prove it *)
lemma "(a::nat) dvd b ==> b dvd c ==> a dvd c"
  apply (elim dvdE)
  apply (rule_tac k = "k * ka" in dvdI)
  apply simp
  done
```

All three define “divides” as a “there exists”, with one small difference: Rocq puts the quotient **first**, *b* = *z* · *a* (`Print Nat.divide` shows it: `fun x y => exists z, y = z * x`), and Lean and Mathlib put it last, *b* = *a* · *c*. Isabelle writes `dvd` in letters, and after `elim dvdE` the goal is `⋀k ka. ⟦b = a * k; c = b * ka⟧ ⟹ a dvd c`: the quotients appear as `k` and `ka`, just as in Chapter 9.
:::

## Connections

- `a ∣ b` is a “there exists”, and you handle it with `use` and `obtain`, as in Chapter 9. `Even n`, another “there exists”, is equivalent to `2 ∣ n`: Mathlib calls it `even_iff_two_dvd`.
- The induction of Chapter 11 works just as well for divisibility: you write the *k* + 1 part as the *k* part plus an obvious multiple.
- Euclid's proof brings together almost everything we've seen: “there exists”, proof by contradiction, `push Not`, `have`.
- Primes come back in Chapter 15, with congruences and Fermat's little theorem, and in the final project on RSA.

## What is still missing

For induction and divisibility, equalities have been enough. But *p* < *n* appeared in Euclid's proof and, in Chapter 11, *n* + 1 ≤ 2*ⁿ*. Inequalities have their own rules: you can add them, but you can't always multiply them; squaring is only guaranteed to keep the order if the numbers are positive… How does Lean handle them, and what tactics are there for them? We'll see it in **Inequalities**.

## Exercises

1. **A quotient.** Prove `(7 : ℕ) ∣ 91`.

2. **A multiple of a multiple.** With `h : a ∣ b`, prove `a ∣ b * c` with `obtain` and `use`.

3. **Combining.** With `ha : 5 ∣ a` and `hb : 5 ∣ b`, prove `5 ∣ 3 * a + b` in a single expression, without tactics.

4. **Always even.** Prove by induction that `2 ∣ n ^ 2 + n`.

5. **Prime or not?** Prove that 101 is prime and that 221 isn't. What are the factors of 221?

6. **Factors and divisors.** What does `#eval Nat.primeFactorsList 1001` give? What about `#eval Nat.gcd 1001 143`?

::::{div}
:class: afondo
7. **1 isn't prime.** Does `norm_num` know that 1 isn't prime? What about 0? Why aren't they prime, according to `Nat.prime_def`?

8. **Why n! + 1?** In Euclid's proof, what would go wrong if you took the smallest prime factor of *n*! instead of the smallest prime factor of *n*! + 1?
::::

## Answers

1. `use 13`: that leaves `91 = 7 * 13`.
2. ```lean
   example (a b c : ℕ) (h : a ∣ b) : a ∣ b * c := by
     obtain ⟨x, hx⟩ := h
     use x * c
     rw [hx]
     ring
   ```
3. `dvd_add (dvd_mul_of_dvd_right ha 3) hb`.
4. ```lean
   theorem two_divides (n : ℕ) : 2 ∣ n ^ 2 + n := by
     induction n
     case zero => simp
     case succ k ih =>
       have h : (k + 1) ^ 2 + (k + 1) = (k ^ 2 + k) + 2 * (k + 1) := by ring
       rw [h]
       exact dvd_add ih (dvd_mul_right 2 _)
   ```
   *n*² + *n* = *n*(*n* + 1), the product of two consecutive numbers: Chapter 7 proved it by cases.
5. `example : Nat.Prime 101 := by norm_num` and `example : ¬ Nat.Prime 221 := by norm_num`. 221 = 13 · 17.
6. `[7, 11, 13]`: 1001 = 7 · 11 · 13. And `143`, because 143 = 11 · 13 divides 1001.

::::{div}
:class: afondo
7. Yes: `norm_num` proves `¬ Nat.Prime 1` and `¬ Nat.Prime 0`. According to `Nat.prime_def`, a prime has to be at least 2. 1 is left out on purpose: if it counted as a prime, the factorization into primes wouldn't be unique (6 = 2 · 3 = 1 · 2 · 3 = …).
8. The smallest prime factor of *n*! could be ≤ *n*: in fact, for *n* ≥ 2, it's 2. The proof needs a number that **no** prime ≤ *n* divides, and *n*! + 1 is one: any prime ≤ *n* divides *n*!, so it leaves remainder 1 when you divide *n*! + 1 by it.
::::
