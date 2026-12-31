---
title: Functions and definitions
subtitle: Giving an idea a name, and having Lean know what it means
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

In math class you write *f*(*x*) = 2*x*, and from then on you talk about *f*(7) or *f*(*f*(3)) without explaining again what *f* is. Giving a calculation a name is what lets you think with it.

In Python you did it with `def`. In Sage, with `f(x) = 2*x`. Lean has `def` too, but with a difference that changes everything: what you define isn't just something you can calculate, it's also something you can **prove** things about.

## The question

How do you define a function of your own in Lean? And what does Lean know about it: only how to calculate it, or also how to reason with what the definition says?

## The idea

A definition has four parts:

```text
def double (n : ℕ) : ℕ := 2 * n
    ──┬─── ───┬───   ┬    ──┬──
     name   input  output value
```

- The **name**, `double`.
- The **inputs**, each with its type: `(n : ℕ)`.
- The **type of the output**, after the colon: `ℕ`.
- Its **value**, after `:=`.

You don't need parentheses to use it: `double 7`. And the function as a whole has a type, `ℕ → ℕ`: “from naturals to naturals”.

:::{important} In Lean you write `double 7`, not `double(7)`
You apply a function by putting the argument after it, separated by a space. Parentheses only group things: `double (double 3)` is the double of the double of 3.
:::

## Building it

### 1 · A function with a name

:::{tip} Predict
What will `#check (double)` answer, with the name in parentheses?
:::

```lean
import Mathlib

def double (n : ℕ) : ℕ := 2 * n

#eval double 7
#eval double (double 3)
#check double 7
#check (double)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The double of a number","etiqueta":"def · #eval · #check","idea":"`def` doesn't print anything: it only defines. After that, you use `double` like any other Lean function.","notas":{"2":"First `double 3` is calculated, which gives 6, and then `double 6`.","3":"`double 7` is a natural number, even though `#check` doesn't calculate it.","4":"In parentheses, `double` is the function as a whole, and its type is `ℕ → ℕ`: from naturals to naturals."}},"archivo":"datos/trazas/02-functions-1.json"}
```

- `double 7` gives `14`, and `double (double 3)` gives `12`.
- `#check double 7` answers `double 7 : ℕ`: without calculating, Lean knows it's a natural number.
- `#check (double)` answers `double : ℕ → ℕ`. The arrow reads “from… to…”: `double` turns one natural number into another.

### 2 · Several inputs, and functions without a name

```lean
import Mathlib

def add3 (a b c : ℕ) : ℕ := a + b + c

#eval add3 1 2 3
#check add3 1
#eval (fun n => n * n) 5
#check fun (n : ℕ) => n * n
#eval [1, 2, 3, 4].map (fun n => n * n)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Functions with several inputs and anonymous functions","etiqueta":"partial application · fun · map","idea":"If you give `add3` only one input, there's no error: you get a function that is waiting for the other two. And with `fun` you write a function without a name, like a lambda in Python.","notas":{"2":"`add3 1` is a function still waiting for two numbers: its type is `ℕ → ℕ → ℕ`.","3":"`fun n => n * n` is the squaring function, without a name. It's applied to 5 directly.","5":"`map` applies the function to each element of the list."}},"archivo":"datos/trazas/02-functions-2.json"}
```

- `add3 1 2 3` gives `6`.
- `#check add3 1` answers `add3 1 : ℕ → ℕ → ℕ`. With a single input, `add3 1` is a function waiting for the other two. This is called **partial application**.
- `fun n => n * n` is a function without a name: “to each *n* it assigns *n* · *n*”. Applied to 5 it gives `25`, and its type is `ℕ → ℕ`.
- `[1, 2, 3, 4].map (fun n => n * n)` applies the function to each element of the list and gives `[1, 4, 9, 16]`.

### 3 · Functions that call themselves

The factorial is defined in two cases: 0! = 1 and (*n* + 1)! = (*n* + 1) · *n*!. In Lean you write it the same way, case by case.

```lean
import Mathlib

def fac : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fac n

#eval fac 5
#eval fac 20

def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

#eval sumTo 100
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Recursion, case by case","etiqueta":"| 0 => … | n + 1 => …","idea":"Each line that starts with `|` is a case: the value of the function at 0, and its value at the number after any given number, using the value at that number.","notas":{"1":"5! = 5 · 4 · 3 · 2 · 1 = 120.","2":"20! has 19 digits, and Lean gives them all.","3":"1 + 2 + … + 100 = 5050, the sum that Gauss is said to have done as a child."}},"archivo":"datos/trazas/02-functions-3.json"}
```

- `fac` is defined by **cases**: `| 0 => 1` gives its value at 0, and `| n + 1 => (n + 1) * fac n` gives its value at the number after any *n*, using `fac n`.
- `fac 5` gives `120` and `fac 20` gives `2432902008176640000`.
- `sumTo n` adds up the numbers from 1 to *n*: `sumTo 100` gives `5050`.
- A function that calls itself is called **recursive**. Notice that each call is on a smaller number: that way the calculation always ends.

### 4 · Proving with a definition

A definition isn't a black box: Lean knows what it says, and you can use it in a proof.

```lean
import Mathlib

def double (n : ℕ) : ℕ := 2 * n

example : double 7 = 14 := by rfl

theorem double_is_sum (n : ℕ) : double n = n + n := by
  unfold double
  ring
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The double of n is n + n","etiqueta":"rfl · unfold · ring","idea":"The first statement is about one specific number, and calculating is enough. The second is about any *n*: you have to open up the definition and reason.","notas":{"1":"`double 7` is 14 by definition: Lean calculates it and sees that both sides match.","2":"Where it said `double n`, it now says what the definition says: `2 * n`.","3":"What's left is an algebraic identity, 2*n* = *n* + *n*, and `ring` checks it for any *n*."}},"archivo":"datos/trazas/02-functions-4.json"}
```

- `example : double 7 = 14 := by rfl` is proved by **calculating**: `rfl` checks that both sides are equal by definition.
- `double_is_sum` is about **any** *n*, and you can't calculate it for all of them. `unfold double` opens up the definition: the goal goes from `double n = n + n` to `2 * n = n + n`.
- `ring` finishes it off: 2*n* = *n* + *n* is an algebraic identity.
- Now `double_is_sum` is a **theorem with a name**: you can use it in other proofs, like a result from the textbook.

::::{div}
:class: afondo
### 5 · Lean requires recursion to end

Why does Lean care that `fac n` calls `fac` on a smaller number? Look at this definition:

```lean
import Mathlib

def bad (n : ℕ) : ℕ := bad n + 1
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A definition Lean rejects","etiqueta":"in depth · termination","espera_error":true,"idea":"`bad n` calls itself with the same `n`: the calculation would never end. Lean doesn't accept it.","notas":{"1":"Lean says it can't prove that the recursion terminates: the parameter `n` doesn't change in the call."}},"archivo":"datos/trazas/02-functions-5.json"}
```

Lean answers with an error: *fail to show termination for bad*. It explains that the parameter `n` doesn't change in the recursive call, so it can't be sure the calculation will end.

It isn't being fussy. If Lean accepted `bad`, you could deduce that `bad 0 = bad 0 + 1` and, subtracting `bad 0` from both sides, that 0 = 1. With a single definition like that, you could prove anything, and the proof assistant would be useless.

That's why, in Lean, every function you define with a plain `def` has to **terminate**. With `fac` and `sumTo` it checks this by itself, because each call is on a smaller number. In harder cases, you have to give it the proof that the function terminates.
::::

:::{admonition} The same idea in three languages
:class: seealso
A definition and a recursive function (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
def double (n : ℕ) : ℕ := 2 * n

def fac : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fac n

#eval fac 5          -- 120
```

```coq
(* Rocq (Coq) *)
Definition double (n : nat) : nat := 2 * n.

Fixpoint fac (n : nat) : nat :=
  match n with
  | 0 => 1
  | S m => n * fac m
  end.

Compute fac 5.       (* = 120 : nat *)
```

```isabelle
(* Isabelle *)
definition double :: "nat => nat" where "double n = 2 * n"

fun fac :: "nat => nat" where
  "fac 0 = 1"
| "fac (Suc n) = Suc n * fac n"

value "fac 5"        (* "120" :: "nat" *)
```

All three keep ordinary definitions separate from recursive ones: in Rocq they're `Definition` and `Fixpoint`, and in Isabelle, `definition` and `fun`. Rocq and Isabelle write “the number after *n*” as `S n` and `Suc n`, and Lean writes it as `n + 1`. And all three check that the recursion terminates: when it accepts `fac`, Isabelle writes *Found termination order*.
:::

## Connections

- In the Python book, `def double(n): return 2 * n` defined something you could only run. Here you can also reason with what it says.
- `fun n => n * n` is Python's `lambda n: n * n` and Julia's `x -> x^2`.
- Recursion case by case, `| 0 => … | n + 1 => …`, is the same idea as **induction**: you say what happens at 0 and how to get from *n* to *n* + 1. In Part III, you'll use induction for proofs, just as here you use recursion for definitions.
- The type `ℕ → ℕ` of a function will be back in Part V, where proofs have types too.

## What is still missing

`sumTo 100` gives 5050, and `sumTo 10` gives 55. In both cases, 2 · `sumTo n` = *n* · (*n* + 1). Is that true for every number? Checking them one by one would never end, and `ring` doesn't work, because `sumTo` is recursive.

To prove it you need two things: to know how to write a precise statement about all numbers, and a way of reasoning that reaches them all. The first is the subject of the next chapter, **Propositions and proofs**. The second, induction, comes in Part III.

## Exercises

1. **Your first function.** Define `triple`, which multiplies by 3, and evaluate `triple 7`.

2. **The type of a function.** What does `#check (triple)` answer?

3. **Without a name.** What does `#eval (fun x => x * x + 1) 4` give?

4. **Partial application.** With the `add3` from section 2, what is the type of `add3 1 2`? And what does `#eval (add3 1 2) 10` give?

5. **Recursion.** What does `#eval sumTo 10` give? Check that 2 · `sumTo 10` = 10 · 11.

6. **Calculating to prove.** Prove that `double 21 = 42`.

::::{div}
:class: afondo
7. **A 0 = 1 that never arrives.** If Lean accepted `def bad (n : ℕ) : ℕ := bad n + 1`, why would you be able to prove 0 = 1?

8. **Another tactic.** In `double_is_sum`, change `ring` to `omega`. Does it still work?
::::

## Answers

1. `def triple (n : ℕ) : ℕ := 3 * n`, and `#eval triple 7` gives `21`.
2. `triple : ℕ → ℕ`.
3. `17`: 4 · 4 + 1.
4. `add3 1 2 : ℕ → ℕ`, a function waiting for one more number. `#eval (add3 1 2) 10` gives `13`.
5. `55`, and 2 · 55 = 110 = 10 · 11.
6. `example : double 21 = 42 := by decide`, or with `by rfl`.

::::{div}
:class: afondo
7. By the definition, `bad 0 = bad 0 + 1`. A number can't be equal to itself plus 1, and subtracting `bad 0` from both sides would leave 0 = 1. Lean doesn't accept `bad`, so the contradiction never gets to appear.
8. Yes. `omega` solves linear equalities and inequalities with naturals and integers, and 2*n* = *n* + *n* is one of them.
::::
