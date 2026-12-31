---
title: Lean as a calculator
subtitle: Every number has a type, and the type decides the calculation
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Ask a calculator what 7 divided by 2 is and it will answer 3.5. Ask Lean and it will answer 3.

That's not a mistake. Ask it what 2 minus 5 is and it will answer 0. That's not a mistake either. And if you ask for 10 divided by 0, it will answer 0, without complaining.

Before you prove anything, you need to know what numbers Lean is working with.

## The question

Why does Lean say 7 / 2 = 3? What type is each number you write, and who decides how the calculation is done?

## The idea

In Lean, **every expression has a type**. The type says what kind of object it is: a natural number, an integer, a fraction, a piece of text… And the type decides what each operation means.

- A number written with nothing else, like `7`, is a **natural number**: 0, 1, 2, 3… Lean calls the type `Nat`, and Mathlib writes it `ℕ`.
- The natural numbers have no negatives and no fractions. That's why `7 / 2` is **integer division**, which gives 3, and `2 - 5` stops at 0: subtraction never goes below zero.
- If you want another type, you say so with a colon: `(2 - 5 : Int)` is a subtraction of **integers**, and it gives −3.

To use Lean as a calculator there are two commands:

| Command | What it does | Example | Lean answers |
|---|---|---|---|
| `#eval` | evaluates the expression | `#eval 7 / 2` | `3` |
| `#check` | gives the type, without calculating | `#check 7 / 2` | `7 / 2 : Nat` |

:::{important} What comes after the colon is the type
`7 / 2 : Nat` reads “7 / 2 is a natural number”. In Lean, the colon always separates a thing from its type. You'll see it on every page of this book.
:::

## Building it

### 1 · Calculating with natural numbers

:::{tip} Predict
What will Lean answer on each line? Think especially about the fourth and the fifth.
:::

```lean
#eval 2 + 3
#eval 7 / 2
#eval 7 % 2
#eval 2 - 5
#eval 10 / 0
#eval 2 ^ 100
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Calculating with natural numbers","etiqueta":"#eval · Nat","idea":"Each `#eval` is a question, and Lean answers in **Lean messages**. All these numbers are natural: no negatives and no fractions.","notas":{"2":"It's **integer division**: 2 goes into 7 three times.","3":"`%` is the **remainder** of the division: 7 = 2 · 3 + 1.","4":"The natural numbers have no negatives: the subtraction stops at 0. It's called **truncated subtraction**.","5":"Dividing by 0 gives 0. It's a convention, and it doesn't break anything: the theorems that would fail with 0 come with the condition that the divisor isn't 0.","6":"Natural numbers in Lean have no limit on their digits: you get 2¹⁰⁰ in full, all 31 digits."}},"archivo":"datos/trazas/01-calculator-1.json"}
```

- `2 + 3` gives `5`, as on any calculator.
- `7 / 2` gives `3`: it's the **quotient** of the integer division. And `7 % 2` gives `1`, the **remainder**: 7 = 2 · 3 + 1.
- `2 - 5` gives `0`. Among the natural numbers there is no −3, so the subtraction stops at zero.
- `10 / 0` gives `0`. Lean needs division to always give some number, and it picks 0. The theorems that would fail with 0 come with the condition that the divisor isn't 0, so this convention doesn't spoil any of them.
- `2 ^ 100` gives `1267650600228229401496703205376`, all 31 digits: natural numbers in Lean have no limit.

### 2 · The type is in charge

The same number can have different types. You choose with a colon, inside parentheses.

```lean
#check 7 / 2
#check (7 : Int)
#eval (2 - 5 : Int)
#eval (-7 / 2 : Int)
#eval (-7 % 2 : Int)
#check 3.5
#eval (0.1 + 0.2 : Float)
#eval (0.1 + 0.2 : Float) == 0.3
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The type decides the calculation","etiqueta":"#check · Int · Float","idea":"`#check` gives the type without calculating. With `Int`, the integers, there are negatives. With `Float`, the computer's decimals, calculations are approximate.","notas":{"3":"In the integers, 2 − 5 really is −3.","4":"−7 = 2 · (−4) + 1: Lean chooses the quotient so that the remainder is never negative.","5":"The remainder is 1, not −1: it's never negative, and always smaller than the divisor.","6":"A number with a decimal point is a `Float`, a computer decimal, like the ones on a calculator.","7":"Lean writes six decimals: 0.300000. But internally it stores something more.","8":"`==` asks whether they are equal, and the answer is `false`: 0.1 + 0.2 and 0.3 are not the same `Float`."}},"archivo":"datos/trazas/01-calculator-2.json"}
```

- `#check 7 / 2` answers `7 / 2 : Nat`, and `#check (7 : Int)` answers `7 : Int`. The same 7, with two different types.
- In `Int`, the integers, `2 - 5` gives `-3`.
- `-7 / 2` gives `-4` and `-7 % 2` gives `1`. Lean chooses the quotient so that the remainder is never negative: −7 = 2 · (−4) + 1. Python gives the same with `//` and `%`.
- `#check 3.5` answers `3.5 : Float`. A number with a decimal point is a `Float`, a computer decimal, with about 16 digits of precision.
- `0.1 + 0.2` in `Float` is printed as `0.300000`, but `(0.1 + 0.2 : Float) == 0.3` gives `false`. It's the same problem as in Python, R, Julia and Sage: 0.1 can't be stored exactly in binary.

### 3 · Exact fractions

With **Mathlib**, Lean's library of mathematics, there are more types of numbers. The one for fractions is `ℚ`, the rational numbers.

```lean
import Mathlib

#eval (7 / 2 : ℚ)
#eval (1 / 3 + 1 / 6 : ℚ)
#eval (0.1 + 0.2 : ℚ)
#eval (0.1 + 0.2 : ℚ) = 0.3
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Fractions that aren't rounded","etiqueta":"ℚ · import Mathlib","idea":"The first line, `import Mathlib`, loads the library of mathematics. In `ℚ`, divisions give exact fractions, and even 0.1 is exactly one tenth.","notas":{"3":"In `ℚ`, 0.1 is the fraction 1/10, exactly. That's why the sum is 3/10.","4":"Now it works: in `ℚ`, 0.1 + 0.2 is exactly 0.3."}},"archivo":"datos/trazas/01-calculator-3.json"}
```

- `(7 / 2 : ℚ)` gives `7 / 2`: the fraction, with no rounding.
- `1 / 3 + 1 / 6` gives `1 / 2`, already simplified.
- In `ℚ`, `0.1` isn't a computer decimal but the fraction 1/10. That's why `0.1 + 0.2` gives `3 / 10`, and the equality with `0.3` gives `true`.

### 4 · From calculating to proving

So far Lean has been calculating. But what Lean is really for is **proving**. A statement like “7 / 2 = 3” can be written as an `example`, with its proof after `:= by`.

```lean
import Mathlib

example : 7 / 2 = 3 := by decide
example : 2 - 5 = 0 := by decide
example : 2 ^ 10 = 1024 := by norm_num
example : (0.1 + 0.2 : ℝ) = 0.3 := by norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Four statements, four proofs","etiqueta":"example · decide · norm_num","idea":"Each `example` is a statement with its proof. Look at the panel: the goal is the statement, and each tactic closes it.","notas":{"1":"`decide` does the calculation in the natural numbers and checks that both sides match.","3":"`norm_num` calculates with numbers of any type.","4":"`ℝ` is the real numbers. In the reals, 0.1 + 0.2 = 0.3 is **exactly** true, and `norm_num` proves it."}},"archivo":"datos/trazas/01-calculator-4.json"}
```

- In each `example`, what goes between `example :` and `:=` is the **statement**, and what goes after `by` is its **proof**.
- `decide` calculates: it checks that 7 / 2 and 3 are the same natural number.
- `norm_num` is the tactic for calculating with numbers: it works for naturals, integers, rationals and reals.
- The last line is about `ℝ`, Mathlib's **real numbers**. In the reals, 0.1 + 0.2 = 0.3 is an exact equality, and `norm_num` proves it. With `Float` it would have been false.

::::{div}
:class: afondo
### 5 · What `#eval` can't do with the reals

Rational numbers can be written down: a fraction is two integers. A real number can't always: √2 has infinitely many digits that never settle into a repeating pattern. In Mathlib, a real number is, internally, given by a sequence of rational numbers that get closer and closer to it (a Cauchy sequence).

```lean
import Mathlib

#eval (2 : ℝ) + 2
example : (2 : ℝ) + 2 = 4 := by decide
example : (2 : ℝ) + 2 = 4 := by norm_num
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"With the reals, you don't calculate: you prove","etiqueta":"in depth · ℝ","espera_error":true,"idea":"`#eval` writes a real number as a sequence that defines it. `decide` doesn't work with the reals: whether two reals are equal can't be decided by calculating. `norm_num` does prove it.","notas":{"1":"You can't check that two reals are equal with a finite calculation: you'd have to compare infinitely many digits."}},"archivo":"datos/trazas/01-calculator-5.json"}
```

- `#eval (2 : ℝ) + 2` writes `Real.ofCauchy (sorry /- 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, ... -/)`. It's the real number as a Cauchy sequence: 4, 4, 4… Lean can't give “the value” of an arbitrary real number, only the first terms of its sequence.
- `decide` **fails**. Lean's message says that `decide` *failed to reduce*, meaning that it couldn't get to `true` or to `false`, and that it got stuck at `Classical.choice`. Whether two reals are equal isn't something you can decide by calculating.
- `norm_num` does prove it. It doesn't calculate the real number: it reasons with the rules of arithmetic.

This is the difference that runs through the whole book: **calculating** and **proving** are not the same thing. Lean can prove things it can't calculate.
::::

:::{admonition} The same idea in three languages
:class: seealso
The three major proof assistants have natural numbers with integer division and truncated subtraction (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

| | Lean | Rocq (Coq) | Isabelle |
|---|---|---|---|
| Calculate | `#eval (7 / 2, 2 - 5)` | `Compute (7 / 2, 2 - 5).` | `value "((7::nat) div 2, (2::nat) - 5)"` |
| Answer | `(3, 0)` | `= (3, 0) : nat * nat` | `"(3, 0)" :: "nat × nat"` |
| Prove 7 / 2 = 3 | `example : 7 / 2 = 3 := by decide` | `Example e : 7 / 2 = 3. Proof. reflexivity. Qed.` | `lemma "(7::nat) div 2 = 3" by simp` |

In Rocq you first need `Require Import Arith.` to use `/`. In Isabelle, integer division is written `div`, and you have to give the type, `nat`, once in each calculation: if you only put it in one of them, Isabelle doesn't know the type of the other one and gives an error. All three make the same choice: in the natural numbers, subtraction never goes below zero.
:::

## Connections

- In the SageMath book, `7/2` gave the fraction 7/2, because Sage treats a number written with nothing else as a Sage integer, and dividing integers gives rationals. In Lean, the same `7 / 2` gives 3, because it's a natural number. Each language decides what a bare number means.
- In Python, integer division is `7 // 2`, and the remainder of −7 divided by 2 is also 1.
- `0.1 + 0.2` doesn't give 0.3 with computer decimals in any language in the collection. In Lean, with `ℚ` or `ℝ`, it does.
- The **remainder** `%` is the basis of divisibility and congruences, in Part III.
- What `decide` does internally is explained in Part V.

## What is still missing

`decide` proved that 7 / 2 = 3 by doing the calculation. But what about a statement about **all** numbers, such as “n + 0 = n for any n”? There's no way to do infinitely many calculations.

For that, you first need to be able to write things of your own: a function that doubles a number, a definition with a name. That's what the next chapter does: **Functions and definitions**.

## Exercises

1. **The quotient and the remainder.** What do `#eval 17 / 5` and `#eval 17 % 5` answer? Check that 5 · quotient + remainder = 17.

2. **Order matters.** In the natural numbers, what do `#eval 3 - 7 + 7` and `#eval 3 + 7 - 7` give?

3. **With integers.** What about `#eval (3 - 7 + 7 : Int)`?

4. **What type?** What does `#check 2 ^ 10` answer?

5. **Negatives.** What do `#eval (-17 / 5 : Int)` and `#eval (-17 % 5 : Int)` give?

6. **Your first proof.** Write an `example` that proves that 17 % 5 = 2.

::::{div}
:class: afondo
7. **An exact decimal?** `#eval (1 / 3 : Float) * 3 == 1` gives `true`. Does that mean `Float`s are exact?

8. **Deciding or reasoning.** Why does `example : (2 : ℝ) + 2 = 4 := by decide` fail when it works with `norm_num`?
::::

## Answers

1. `3` and `2`. 5 · 3 + 2 = 17.
2. `7` and `3`. In the first one, `3 - 7` stops at 0, and 0 + 7 = 7. In the second, 3 + 7 = 10 and 10 − 7 = 3. In the natural numbers, the order of the operations changes the result.
3. `3`: in the integers, 3 − 7 = −4 and −4 + 7 = 3.
4. `2 ^ 10 : Nat`. `#check` doesn't calculate: it writes the expression as is, with its type.
5. `-4` and `3`: −17 = 5 · (−4) + 3, with the remainder between 0 and 4.
6. `example : 17 % 5 = 2 := by decide`.

::::{div}
:class: afondo
7. No. 1/3 is stored rounded, and when you multiply by 3 the rounding happens to cancel out exactly. Other times it doesn't: `(0.1 + 0.2 : Float) == 0.3` gives `false`.
8. `decide` needs a way to check the equality by calculating, and for the reals there isn't one: Lean gets stuck at `Classical.choice`. `norm_num` doesn't calculate the real number; it applies the rules of arithmetic to 2 + 2.
::::
