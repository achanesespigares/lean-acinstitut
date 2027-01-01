---
title: Propositions as types
subtitle: A statement is a type, and its proof is an object of that type
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

In Chapter 3, `#check commutes 3 5` answered `commutes 3 5 : 3 + 5 = 5 + 3`, and there we said something that we left for later: **the type of a proof is what it proves**. In Chapter 20, `exact?` suggested `exact Nat.add_comm a b`, and what comes after `exact` wasn't a tactic but an object.

This chapter opens Part V, which looks inside Lean, and it starts with that sentence. It's the idea everything else is built on: in Lean, to prove is to **build an object**.

## The question

If a proof is an object, what kind of object is it? What is a proof of “if *p*, then *q*”? What about “*p* and *q*”, or “there exists an *n* such that…”? And what do the tactics do, then?

## The idea

Each logical connective corresponds to a way of building objects. This is the **Curry–Howard correspondence**, and in Lean it isn't an analogy: it's literal.

| Logic | Types | A proof is… | In Lean |
|---|---|---|---|
| proposition *p* | a type `p : Prop` | an object of that type | `h : p` |
| *p* → *q* | a function type | a function that turns proofs of *p* into proofs of *q* | `fun hp => …` |
| *p* ∧ *q* | a type of pairs | a pair: a proof of *p* and one of *q* | `⟨hp, hq⟩` |
| *p* ∨ *q* | a tagged union | a proof of one of the two, with a tag for the side | `Or.inl hp`, `Or.inr hq` |
| ∀ *x*, *P x* | functions that depend on *x* | a function that, for each *x*, gives a proof of *P x* | `fun x => …` |
| ∃ *x*, *P x* | pairs with a witness | a pair: the witness and the proof that it satisfies *P* | `⟨3, …⟩` |
| False | an empty type | (there aren't any) | — |
| ¬*p* | *p* → False | a function that turns a proof of *p* into one of False | `fun hp => …` |

:::{important} Tactics build the object for you
When you write `intro`, `constructor` or `use`, you're still building an object: you just do it **piece by piece**. Each tactic fills in a piece and leaves holes, which are the goals in the panel. When there are no holes left, the object is complete. `#print` shows the finished object.
:::

## Building it

### 1 · Everything has a type

:::{tip} Predict
If `3 : ℕ` says that 3 is a natural number, what do you think `#check Nat.add_comm 2 3` will answer?
:::

```lean
import Mathlib

#check (3 : ℕ)
#check ℕ
#check 2 + 2 = 4
#check Prop
#check Nat.add_comm
#check Nat.add_comm 2 3
#check (rfl : 2 + 2 = 4)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Everything has a type","etiqueta":"#check · Prop · Type","idea":"Numbers have a type, types have a type, statements have a type… and so do proofs: the type of a proof is the statement it proves.","notas":{"1":"3 is an object of type ℕ.","2":"ℕ is, in turn, an object: of type `Type`, the type of data types.","3":"A statement is an object of type `Prop`.","4":"And `Prop` is a type like any other.","5":"`Nat.add_comm` is a function: you give it *n* and *m*, and it returns a proof of *n* + *m* = *m* + *n*.","6":"Applied to 2 and 3, it's a proof of 2 + 3 = 3 + 2. Its type is that statement.","7":"`rfl` proves that something is equal to itself: its type is 2 + 2 = 2 + 2. Lean accepts it as a proof of 2 + 2 = 4 because, when you calculate, 2 + 2 and 4 are the same."}},"archivo":"datos/trazas/21-propositions-as-types-1.json"}
```

- The colon reads “is of type”: `3 : ℕ` is “3 is a natural number”, and `Nat.add_comm 2 3 : 2 + 3 = 3 + 2` is “this is a proof that 2 + 3 = 3 + 2”.
- `Nat.add_comm` without arguments is a **function**: `(n m : ℕ)` are its inputs, and what it returns is a proof. A theorem with a “for all” is a machine for making proofs.
- The `rfl` line is a small preview of Chapter 24: Lean compares types by **calculating**. To Lean, `2 + 2 = 4` and `2 + 2 = 2 + 2` are the same type, because 4 and 2 + 2 give the same result when calculated.

### 2 · An implication is a function

To prove “if *p*, then *r*”, on the board you say “suppose *p*” and get to *r*. That's exactly a function: it receives a proof of *p* and returns a proof of *r*.

```lean
import Mathlib

theorem chain (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  exact hqr (hpq hp)

#print chain

example (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r :=
  fun hp => hqr (hpq hp)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"To assume is to receive","etiqueta":"→ · fun · #print","idea":"`intro hp` opens a function that receives a proof `hp` of *p*. `exact` hands over what the function returns. `#print` shows the finished function, and the `example` writes it directly, without tactics.","notas":{"1":"“Suppose *p*”: the function receives `hp : p`.","2":"From `hp`, `hpq` gives a proof of *q*, and from that `hqr` gives one of *r*. To apply an implication is to **apply a function**. What `#print` writes is the object you've built: `fun p q r hpq hqr hp => hqr (hpq hp)`."}},"archivo":"datos/trazas/21-propositions-as-types-2.json"}
```

- `#print chain` writes `fun p q r hpq hqr hp => hqr (hpq hp)`. It's a function with six inputs: the three propositions, the two hypotheses and the proof of *p* that `intro` brought in.
- `hpq hp` is **applying** `hpq` to `hp`. The rule of *modus ponens* (“if *p* → *q* and *p*, then *q*”) is nothing more than applying a function to its input.
- The `example` writes the same object by hand, with `fun`, as in Chapter 6 (`fun h => ⟨h.2, h.1⟩`). Tactics or term: the result is the same object.
- The type of `chain` is `∀ (p q r : Prop), (p → q) → (q → r) → p → r`. The arrows are the ones for functions in Chapter 2: `ℕ → ℕ` was “from naturals to naturals”, and `p → q` is “from proofs of *p* to proofs of *q*”.

### 3 · “And” is a pair; “or” is a tag

```lean
import Mathlib

theorem swap_pair (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor
  · exact h.2
  · exact h.1

#print swap_pair

theorem left_or (p q : Prop) (hp : p) : p ∨ q := by
  left
  exact hp

#print left_or
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Pairs and tags","etiqueta":"∧ · ∨ · ⟨ , ⟩ · Or.inl","idea":"A proof of *q* ∧ *p* is a pair: first a proof of *q*, then one of *p*. A proof of *p* ∨ *q* is a proof of one of the two sides, with a tag that says which one: `Or.inl` (left) or `Or.inr` (right).","notas":{"1":"`constructor` starts building the pair: it leaves a hole for each component.","2":"First component: the second half of `h`.","3":"Second component: the first half. The pair is complete.","4":"In the messages, `#print swap_pair` shows the finished pair: `⟨h.right, h.left⟩`. Now `left` chooses the tag for the left side, `Or.inl`, and leaves a hole for the proof of *p*.","5":"The hole is filled with `hp`. The object is `Or.inl hp`."}},"archivo":"datos/trazas/21-propositions-as-types-3.json"}
```

- `#print swap_pair` writes `fun p q h => ⟨h.right, h.left⟩`. The angle brackets `⟨ , ⟩` build a pair; `h.1` and `h.2` are another way of writing `h.left` and `h.right`, the two halves.
- `#print left_or` writes `fun p q hp => Or.inl hp`. A proof of an “or” **carries the tag of the side** that was proved. That's why, to use an “or”, you have to look at the tag: it's the reasoning by cases of Chapter 7.
- `constructor` and `left` aren't magic: `constructor` uses the only constructor of `∧`, `And.intro`, and `left` uses the first of the two constructors of `∨`, `Or.inl`. The connectives are types defined by their constructors, and you can see them with `#print And` and `#print Or`.

### 4 · “For all” is a function; “there exists” is a pair

```lean
import Mathlib

theorem all_n : ∀ n : ℕ, n + 0 = n := by
  intro n
  rfl

#print all_n

theorem some_n : ∃ n : ℕ, n + n = 6 := by
  use 3

#print some_n
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Functions and witnesses","etiqueta":"∀ · ∃ · fun · Exists.intro","idea":"A proof of ∀ *n*, *P n* is a function that, for each *n*, gives a proof of *P n*. A proof of ∃ *n*, *P n* is a pair: a specific *n*, the witness, and a proof that it satisfies *P*.","notas":{"1":"“Let *n* be any natural number”: the function receives an *n*.","2":"For that *n*, the proof is `rfl`.","3":"`#print all_n` shows the function: `fun n => Eq.refl (n + 0)`. For the “there exists”, the witness is 3, and `use` checks on its own that 3 + 3 = 6. The object: `Exists.intro 3 (Eq.refl (3 + 3))`."}},"archivo":"datos/trazas/21-propositions-as-types-4.json"}
```

- `#print all_n` writes `fun n => Eq.refl (n + 0)`: a function that, to each *n*, assigns a proof of *n* + 0 = *n*. `rfl` is `Eq.refl` with the value left for Lean to fill in.
- The difference from an implication is that **the type of the result depends on the input**: for *n* = 5 the function gives a proof of 5 + 0 = 5, and for *n* = 7, one of 7 + 0 = 7. These are dependent functions, and Chapter 22 takes a close look at them.
- `#print some_n` writes `Exists.intro 3 (Eq.refl (3 + 3))`. It's the pair ⟨witness, proof⟩, which you can also write directly: `⟨3, rfl⟩`.
- That's why a proof of “there exists” built this way always has **a specific example inside**. It isn't enough to convince someone that there is one: you have to give it.

::::{div}
:class: afondo
### 5 · False, negation, and why all proofs are equal

```lean
import Mathlib

#print False
#print Not

example (p : Prop) (h : False) : p := by
  exact h.elim

example : ¬ False := by
  intro h
  exact h

example (h1 h2 : 2 + 2 = 4) : h1 = h2 := by
  rfl
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The empty type","etiqueta":"in depth · False · Not · proof irrelevance","idea":"`False` is a type with no constructors: there's no way to make a proof of it. `Not p` is, by definition, `p → False`. And two proofs of the same statement are, to Lean, the same object.","notas":{"1":"If we had a proof of False, we'd have one of anything: `h.elim` does it (*ex falso quodlibet*).","2":"¬False is False → False: you assume a proof of False…","3":"…and return it as is. It's the identity function.","4":"Any two proofs of 2 + 2 = 4 are equal, and `rfl` sees it right away."}},"archivo":"datos/trazas/21-propositions-as-types-5.json"}
```

`#print False` answers `inductive False : Prop` with an **empty** list of constructors. You define a type by giving the ways to build its objects; `False` has none. That's why there are no proofs of False, and that's why a contradiction is so powerful: if you really had a proof `h : False`, `h.elim` would turn it into a proof of anything. There's nothing to build, because that case can't happen.

`#print Not` answers `fun a => a → False`. Negation isn't a separate connective: ¬*p* **is** *p* → False. That's why, in Chapter 8, proving ¬*p* started with `intro`: you have to build a function that, from a proof of *p*, reaches False. And ¬False is False → False, which you prove with the identity function, `fun h => h`.

The last example is stranger: two proofs `h1` and `h2` of the same statement are equal, and `rfl` accepts it without looking at how they're made. This is **proof irrelevance**: in `Prop`, the only thing that matters about a proof is that it exists, not which one it is. Data is different: two natural numbers `a b : ℕ` aren't equal just like that, and `rfl` would fail. That's the difference between `Prop` and `Type`: in `Type` it matters which object you have (3 isn't 5); in `Prop`, only whether you have one.
::::

:::{admonition} The same idea in three languages
:class: seealso
“If *p* → *q* and *q* → *r*, then *p* → *r*”, written as a function, and what each system keeps after proving it (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: the proof is a function
example (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r :=
  fun hp => hqr (hpq hp)
-- #print after the proof with tactics: fun p q r hpq hqr hp => hqr (hpq hp)
```

```coq
(* Rocq (Coq): it's a function too *)
Lemma chain (p q r : Prop) (hpq : p -> q) (hqr : q -> r) : p -> r.
Proof.
  intro hp. apply hqr. apply hpq. exact hp.
Qed.
Print chain.
(* chain =
   fun (p q r : Prop) (hpq : p -> q) (hqr : q -> r) (hp : p) => hqr (hpq hp) *)
```

```isabelle
(* Isabelle: a proposition is a term of type bool *)
term "p \<longrightarrow> q"
(* "p \<longrightarrow> q" :: "bool" *)
lemma chain: "(p \<longrightarrow> q) \<Longrightarrow> (q \<longrightarrow> r) \<Longrightarrow> p \<longrightarrow> r"
  by blast
```

Lean and Rocq share the idea of this chapter: both are built on a type theory, and in both the proof **is** an object. In Rocq, `Print chain` shows the same function as in Lean, after proving it with tactics. Isabelle/HOL works differently: a proposition is a term of type `bool`, true or false, and a theorem isn't an object of the logic but something separate that only the kernel can make (this is the LCF architecture). All three reach the same level of confidence, by different routes.
:::

## Connections

- Chapter 3 already gave a hint: `#check commutes 3 5` showed that the type of a proof is the statement it proves.
- `fun h => ⟨h.2, h.1⟩` in Chapter 6 was a proof written as a term; now you can see that they all are.
- The functions of Chapter 2 (`fun n => n * n`) and implications are the same thing: `ℕ → ℕ` and `p → q` are written with the same arrow because they're the same.
- The `intro` in Chapter 8 for ¬*p* makes sense because ¬*p* is *p* → False.
- `exact?` in Chapter 20 looks for an **object** whose type is the goal.

## What is still missing

`#check` said `Prop : Type`. But then what is the type of `Type`? If it were `Type`, we'd have a type that contains itself, and that, like the barber paradox, causes trouble. Lean answers `Type : Type 1`, and `Type 1 : Type 2`, and so on forever: a staircase of **universes**. And in section 4 there was a function whose output type depended on the input. Both things are the subject of **Dependent types and universes**.

## Exercises

1. **The identity.** Write, without tactics, a proof of `p → p`.

2. **Chaining twice.** Write, without tactics, a proof of `(p → q) → (q → r) → p → r`. How many inputs does the function have?

3. **Choosing a side.** Write, without tactics, a proof of `p → q ∨ p`. Which tag does it carry?

4. **A witness.** Write, without tactics, a proof of `∃ n : ℕ, n + n = 10`.

5. **The type of a proof.** What does `#check Nat.le_refl 5` answer? What does that object prove?

6. **The negation of false.** Write, without tactics, a proof of `¬ False`.

::::{div}
:class: afondo
7. **Ex falso.** Write, without tactics, a proof of `False → p` for an arbitrary *p*.

8. **Equal proofs?** Prove with `rfl` that two proofs `h1 h2 : 3 < 5` are equal. Why can't you prove in the same way that two natural numbers `a b : ℕ` are equal?
::::

## Answers

1. `example (p : Prop) : p → p := fun h => h`. It receives a proof of *p* and returns it as is.
2. `example (p q r : Prop) : (p → q) → (q → r) → p → r := fun hpq hqr hp => hqr (hpq hp)`. Three inputs: the two implications and the proof of *p*.
3. `example (p q : Prop) : p → q ∨ p := fun hp => Or.inr hp`. The tag for the right side, `Or.inr`, because *p* is on the right of the “or”.
4. `example : ∃ n : ℕ, n + n = 10 := ⟨5, rfl⟩`. The witness is 5, and `rfl` checks 5 + 5 = 10 by calculating.
5. `Nat.le_refl 5 : 5 ≤ 5`. It's a proof that 5 ≤ 5: `Nat.le_refl` is the reflexive property, applied to 5.
6. `example : ¬ False := fun h => h`. ¬False is False → False, and the identity works.

::::{div}
:class: afondo
7. `example (p : Prop) : False → p := fun h => h.elim`. `False.elim` works too.
8. `example (h1 h2 : 3 < 5) : h1 = h2 := rfl`. It works because of proof irrelevance: in `Prop`, two proofs of the same thing are the same object. With `a b : ℕ`, `a = b` isn't true in general (it could be that *a* = 1 and *b* = 2): natural numbers are data, they live in `Type`, and there each object is different.
::::
