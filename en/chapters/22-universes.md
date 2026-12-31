---
title: Dependent types and universes
subtitle: Types that depend on a number, and an endless staircase of types
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Chapter 21 left two loose ends. The first: `#check Prop` answers `Prop : Type`, so types have a type too. And what is the type of `Type`? The second: a proof of ∀ *n*, *n* + 0 = *n* is a function whose **result changes type** depending on the input: for *n* = 5 it returns a proof of 5 + 0 = 5, and for *n* = 7, one of 7 + 0 = 7.

In mathematics this is so common that you don't even notice it. In “let *v* be a vector in ℝⁿ”, *v* is an object whose type depends on a number, *n*. “For each *n*, the identity matrix of size *n*” is a function that gives, in each case, an object of a different type. Lean has this built in, and it's called **dependent types**.

## The question

Can a type depend on a number? What is a function whose output type depends on the input? And what is above `Type`?

## The idea

| Concept | Notation in Lean | Example |
|---|---|---|
| Function | `A → B` | `ℕ → ℕ`: from naturals to naturals |
| Type that depends on a number | `Fin n`, `Vector ℕ n` | `Fin 3`: the natural numbers less than 3 |
| Dependent function | `(x : A) → B x` | `(n : ℕ) → Fin (n + 1)`: for each *n*, a number less than *n* + 1 |
| …if the result is a proposition | `∀ x : A, P x` | `∀ n : ℕ, n ≤ n`: the same arrow, written with ∀ |
| Dependent pair | `(x : A) × B x` | `(n : ℕ) × Fin n`: an *n* and a number less than it |
| Subtype | `{x : A // P x}` | `{n : ℕ // Even n}`: a natural number and the proof that it's even |
| Universes | `Prop`, `Type`, `Type 1`, `Type 2`… | `Prop : Type`, `Type : Type 1`, `Type 1 : Type 2`… |

:::{important} ∀ is an arrow
The “for all” of logic and the dependent function are **the same construction**. `∀ n : ℕ, n ≤ n` and `(n : ℕ) → n ≤ n` are the same expression: Lean writes ∀ when the result is a proposition, and the arrow with parentheses when it's data. That's why, in Chapter 21, proving a ∀ meant building a function.
:::

## Building it

### 1 · The staircase of universes

:::{tip} Predict
`ℕ : Type` and `Prop : Type`. What do you think `#check Type` will answer? What about `#check Type → Type`?
:::

```lean
import Mathlib

#check ℕ
#check Prop
#check Type
#check Type 1
#check ℕ → ℕ
#check Type → Type
#check List
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"An endless staircase","etiqueta":"universes · Prop · Type · Type 1","idea":"Each type lives in a **universe**: `ℕ` and `Prop` in `Type`, `Type` in `Type 1`, `Type 1` in `Type 2`… No type has itself as its type. And what you build out of types lives in the universe of the highest one.","notas":{"1":"The natural numbers are a data type: they live in `Type`.","2":"Propositions also form a type, and it lives in `Type`.","3":"`Type` isn't of type `Type`: it's of type `Type 1`, one floor up.","4":"And `Type 1` lives in `Type 2`. The staircase never ends.","5":"Functions between natural numbers are still in `Type`.","6":"But a function that takes a type and returns a type goes up one floor: `Type 1`.","7":"`List` accepts types from any floor: `List.{u}` says that it works in whichever universe *u* is needed, and the list stays on that same floor."}},"archivo":"datos/trazas/22-universes-1.json"}
```

- The floors of the staircase are called **universes**. `ℕ` and `Prop` live on the floor called `Type`; `Type` itself lives one floor up, in `Type 1`; and so on forever. Lean also numbers them another way, `Sort 0 = Prop`, `Sort 1 = Type`, `Sort 2 = Type 1`…, but in practice you use the names in the table.
- The rule is simple: **what you build out of types lives on the floor of the highest one**. `ℕ → ℕ` only uses `ℕ`, which is in `Type`, and stays in `Type`. `Type → Type` talks about `Type` itself, and that's why it goes up to `Type 1`.
- `List.{u}` has a universe parameter, *u*. It's a definition that works **on every floor at once**: there are lists of numbers (in `Type`), lists of types (in `Type 1`)… This is called universe polymorphism.

### 2 · A type that depends on a number

`Fin n` is the type of the natural numbers less than *n*: `Fin 3` has exactly three elements, 0, 1 and 2. `Vector ℕ n` is the type of the lists of natural numbers of length exactly *n*. In both, **the type depends on a number**.

```lean
import Mathlib

#check Fin 3
#eval (2 : Fin 3) + 2

def zeros (n : ℕ) : Vector ℕ n := Vector.replicate n 0

#check zeros
#eval zeros 3

def v : Vector ℕ 3 := #v[10, 20, 30]

#eval v[1]
#eval v[3]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The type carries the length","etiqueta":"Fin n · Vector ℕ n · safe positions","espera_error":true,"idea":"Since the length of `v` is in its type, `Vector ℕ 3`, Lean knows before running anything which positions exist. Asking for position 3 of a vector with three elements isn't a failure at runtime: it's an error as you write it.","notas":{"1":"`Fin 3` is a type: the type of the natural numbers less than 3.","2":"In `Fin 3` you count as on a clock with three hours: 2 + 2 = 4, which is 1 (modulo 3).","3":"The type of `zeros` depends on its input: `zeros n` is a vector of length *n*, whatever *n* is.","4":"`zeros 3` is a vector of three zeros.","5":"The positions of a vector of length 3 are 0, 1 and 2. Position 1 holds 20.","6":"Position 3 doesn't exist, and Lean says so without running anything: it can't prove `3 < 3`."}},"archivo":"datos/trazas/22-universes-2.json"}
```

- `Fin 3` is a type, like `ℕ`, but with only three elements. You add the numbers in `Fin n` **modulo *n***: it's clock arithmetic, the same as in `ZMod` (Chapter 15).
- `zeros` has type `(n : ℕ) → Vector ℕ n`, although `#check` writes it as `zeros (n : ℕ) : Vector ℕ n`. It's a dependent function: its result has a different type for each *n*.
- The important part is the last `#eval`. To read `v[3]`, Lean needs a proof that 3 is a valid position, that is, of `3 < 3`, and there is none. The error shows the goal it couldn't close: `⊢ 3 < 3`. In other languages, going past the end of a list is a failure **at runtime**; here Lean won't even let you write it.

### 3 · The same arrow for data and for proofs

```lean
import Mathlib

def lastOne (n : ℕ) : Fin (n + 1) := Fin.last n

#check lastOne
#eval lastOne 4
#check (n : ℕ) → Fin (n + 1)
#check (n : ℕ) → n ≤ n
#check fun n : ℕ => Nat.le_refl n
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Data and proofs, with the same arrow","etiqueta":"(x : A) → B x · ∀","idea":"A dependent function that returns data and a proof of a “for all” are the same construction. Only the floor changes: the first lives in `Type`, the second in `Prop`, and Lean writes ∀.","notas":{"1":"`lastOne n` is the largest element of `Fin (n + 1)`, which is *n*. Its output type depends on *n*.","2":"For *n* = 4, the last one in `Fin 5` is 4.","3":"The type of `lastOne`, written with the dependent arrow. It's a data type: it lives in `Type`.","4":"The same arrow, but the result is a proposition: Lean writes it with ∀ and it lives in `Prop`.","5":"And a function of that type is a proof: to each *n* it gives a proof of *n* ≤ *n*."}},"archivo":"datos/trazas/22-universes-3.json"}
```

- `(n : ℕ) → Fin (n + 1)` and `(n : ℕ) → n ≤ n` are written the same way. The only difference is where the result lives: `Fin (n + 1)` is a data type, and `n ≤ n` is a proposition.
- When the result is a proposition, Lean prefers to write `∀ (n : ℕ), n ≤ n`. But it's the same arrow: the “for all” of logic **is** a dependent function.
- `fun n => Nat.le_refl n` is, at the same time, a function (you give it an *n* and it returns something) and a proof (of ∀ *n*, *n* ≤ *n*). It's the correspondence of Chapter 21, in its full form.

### 4 · Dependent pairs and subtypes

If the dependent function generalizes the arrow, the dependent pair generalizes the pair. In `(n : ℕ) × Fin n`, the second component has a type that depends on the first. And one very useful case is the **subtype**: a piece of data together with a proof that it satisfies something.

```lean
import Mathlib

def four : {n : ℕ // Even n} := ⟨4, ⟨2, rfl⟩⟩

#eval four.val
#check four.property
#check four
#check (⟨3, 2⟩ : (n : ℕ) × Fin n)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"A piece of data with its certificate","etiqueta":"subtype · {x // P x} · dependent pair","idea":"An object of `{n : ℕ // Even n}` is a pair: a natural number and a proof that it's even. You can get the number out and use it (`.val`); the proof travels with it (`.property`).","notas":{"1":"The first component is the number, 4.","2":"The second is the proof that it's even. The arrow ↑ converts the pair into its number.","3":"The type of `four`: the even natural numbers, each with its proof.","4":"A dependent pair: the 3, and an element of `Fin 3` (here the 2). The second component has to be less than the first."}},"archivo":"datos/trazas/22-universes-4.json"}
```

- `{n : ℕ // Even n}` reads “the natural numbers *n* such that *n* is even”. Each element is a pair ⟨number, proof⟩. The proof `⟨2, rfl⟩` says that 4 = 2 + 2: `Even 4` is defined as “there exists *r* with 4 = *r* + *r*”.
- It looks a lot like ∃ *n*, Even *n*, which is also a pair ⟨witness, proof⟩, as you saw in Chapter 21. The difference is in the universe: ∃ lives in `Prop`, and because of proof irrelevance **you can't get the witness out** to calculate with it. The subtype lives in `Type`, and `.val` returns the number.
- In `(n : ℕ) × Fin n` the second component depends on the first: if the first is 3, the second has to be in `Fin 3`.

::::{div}
:class: afondo
### 5 · Why a staircase, and why `Prop` is special

```lean
import Mathlib

#check ∀ p : Prop, p → p
#check (α : Type) → α → α
#check @id
#check id 3
#check id (Nat.le_refl 2)
example : Type := Type
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"No type contains itself","etiqueta":"in depth · Girard · impredicativity · Sort u","espera_error":true,"idea":"If `Type` were of type `Type`, you could prove False: that's Girard's paradox. That's why the staircase has no end. `Prop` is the exception: a proposition that talks about all propositions is still a proposition.","notas":{"1":"It quantifies over all propositions, and even so it lives in `Prop`. `Prop` is **impredicative**.","2":"The same with types goes up one floor: quantifying over `Type` gives something in `Type 1`.","3":"`id` works on any floor: `Sort u_1` includes `Prop` and every `Type`.","4":"Applied to a number…","5":"…and applied to a proof. The same function, on two different floors.","6":"`Type` isn't of type `Type`, and Lean rejects it: `Type` is of type `Type 1`."}},"archivo":"datos/trazas/22-universes-5.json"}
```

Why not a single `Type` that contains itself? Because the theory would be **inconsistent**. Jean-Yves Girard proved in 1972 that, in a type theory with `Type : Type`, you can build a proof of False. It's a cousin of Russell's paradox (the set of all sets that don't contain themselves), and the solution is the usual one: levels. Each floor can only talk about the ones below. That's why the last example gives an error: `Type` lives in `Type 1`, not in `Type`.

`Prop` is the exception, and a useful one. `∀ p : Prop, p → p` talks about **all** propositions, itself included, and even so it's a proposition: it lives in `Prop`, not in `Type`. We say that `Prop` is **impredicative**. `Type` isn't like that: `(α : Type) → α → α` goes up to `Type 1`. The impredicativity of `Prop` causes no paradoxes because Lean doesn't let you get data out of a proof: all that matters about a proof is that it exists (the proof irrelevance of Chapter 21), so you can't use it to build data that chases its own tail.

Finally, `#check @id` shows `{α : Sort u_1} → α → α`. `Sort u` is the full staircase, with `Prop` on the ground floor: `Sort 0 = Prop`, `Sort 1 = Type`, `Sort 2 = Type 1`… A single definition of `id` works for numbers (`id 3 : ℕ`) and for proofs (`id (Nat.le_refl 2) : 2 ≤ 2`). It's the universe polymorphism of `List.{u}`, taken all the way down to `Prop`.
::::

:::{admonition} The same idea in three languages
:class: seealso
The numbers less than 3 as a **type**, and the type of `Type` (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
#check Fin 3   -- Fin 3 : Type
#check Type    -- Type : Type 1
```

```coq
(* Rocq (Coq) *)
Require Import Coq.Vectors.Fin.
Check Fin.t 3.   (* t 3 : Set *)
Check Type.      (* Type : Type      ← the levels, hidden *)
Set Printing Universes.
Check Type.      (* Type@{u.2} : Type@{u.2+1} *)
```

```isabelle
(* Isabelle: there are no dependent types; you use a set *)
term "{..<(3::nat)}"
(* "{..<3}" :: "nat set" *)
lemma "card {..<(3::nat)} = 3" by simp
```

Lean and Rocq have dependent types and a staircase of universes. Rocq hides it: `Check Type` answers `Type : Type`, which looks like Girard's paradox, but with `Set Printing Universes` the levels appear, `Type@{u.2} : Type@{u.2+1}`. Rocq puts them in by itself, out of sight. In Isabelle/HOL a type can't depend on a number: types and values are kept apart. The numbers less than 3 are written as a **set**, `{..<3}`, of type `nat set`, and its size is a theorem, not part of the type.
:::

## Connections

- Chapter 21 showed that you prove ∀ with a function; here you see that it's a **dependent function**.
- ∃ from Chapter 21 and the subtype `{x // P x}` are the same pair in two universes: `Prop` and `Type`.
- `Fin n` has the same arithmetic as `ZMod n` in Chapter 15.
- Universe parameters, `List.{u}` and `Sort u_1`, already appeared in the `#check`s of Chapter 20 (`mul_comm.{u_1}`).

## What is still missing

`v[3]` gave an error because Lean couldn't prove `3 < 3`. For `v[1]`, on the other hand, someone proved `1 < 3` without us asking. Who? An automatic tactic, the same kind of machine as `simp`, `omega` or `decide`. We've used them dozens of times as black boxes: you write `omega` and the goal disappears. What do they do internally? Why does `omega` solve some things and not others? We open them up in **What `simp`, `omega` and `decide` do**.

## Exercises

1. **Higher up.** What does `#check Type 2` answer?

2. **A family of types.** Which universe does `ℕ → Type` live in? Why?

3. **A vector of ones.** Define `ones (n : ℕ) : Vector ℕ n` with all its elements equal to 1, and evaluate `ones 4`.

4. **The five-hour clock.** What does `#eval (7 : Fin 5)` answer? Why?

5. **A subtype.** Define `six : {n : ℕ // n % 3 = 0}` with the number 6, and get the number out with `.val`.

6. **The type of a family of vectors.** What does `#check (n : ℕ) → Vector ℕ n` answer? Is it a data type or a proposition?

::::{div}
:class: afondo
7. **Which floor?** Which universe do `(α : Type 1) → α` and `∀ p : Prop, p ∨ ¬p` live in? Why don't they go up in the same way?

8. **Fixing the error.** `example : Type := Type` gives an error. What do you have to change to make it work?
::::

## Answers

1. `Type 2 : Type 3`. Each floor lives in the next one.
2. `ℕ → Type : Type 1`. The result of the function is a type, and `Type` lives in `Type 1`: what you build goes up to the floor of the highest one.
3. `def ones (n : ℕ) : Vector ℕ n := Vector.replicate n 1`, and `#eval ones 4` gives `#v[1, 1, 1, 1]`.
4. `2`. In `Fin 5` the numbers wrap around when they reach 5, like a clock: 7 is 2 modulo 5.
5. `def six : {n : ℕ // n % 3 = 0} := ⟨6, rfl⟩`, and `#eval six.val` gives `6`. `rfl` works because 6 % 3 = 0 is checked by calculating.
6. `(n : ℕ) → Vector ℕ n : Type`. It's a data type: the type of the functions that, to each *n*, assign a vector of length *n*.

::::{div}
:class: afondo
7. `(α : Type 1) → α : Type 2`, because quantifying over `Type 1` goes up one floor. `∀ p : Prop, p ∨ ¬p : Prop`, because `Prop` is impredicative: quantifying over propositions gives another proposition.
8. `example : Type 1 := Type`. `Type` lives in `Type 1`.
::::
