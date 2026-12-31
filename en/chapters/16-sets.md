---
title: Sets
subtitle: "Being an element, being contained, being equal: it all comes down to logic"
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Sets are everywhere: the even numbers, the primes, the domain of a function, the solutions of an equation, the interval (0, 1). On the board you draw them as Venn diagrams and work with them quite visually: the intersection is the part in common, the union is everything together.

But a diagram isn't a proof. To prove that *A* ∩ *B* ⊆ *A*, or that two sets are equal, you have to go down to the elements: “let *x* be any element…”. And there sets turn into logic: ∩ is “and”, ∪ is “or”, ⊆ is “if… then”, the complement is “not”. Everything from Part II works here just as it is.

## The question

How do you write a set in Lean? How do you prove that an element belongs to it, that one set is contained in another, or that two sets are equal?

## The idea

Every set operation is a logical connective in disguise. That's why the tactics are the same as in Part II:

| Sets | It means | Logic | To prove it |
|---|---|---|---|
| *x* ∈ {*x* ∣ *p x*} | *x* satisfies *p* | *p x* | whatever *p* asks for |
| *A* ⊆ *B* | every element of *A* is in *B* | ∀ *x*, *x* ∈ *A* → *x* ∈ *B* | `intro x hx` |
| *x* ∈ *A* ∩ *B* | *x* is in both | *x* ∈ *A* ∧ *x* ∈ *B* | `constructor` / `⟨_, _⟩` |
| *x* ∈ *A* ∪ *B* | *x* is in at least one | *x* ∈ *A* ∨ *x* ∈ *B* | `left` / `right` |
| *x* ∈ *A*ᶜ | *x* isn't in *A* | ¬(*x* ∈ *A*) | `intro` |
| *A* = *B* | they have the same elements | ∀ *x*, *x* ∈ *A* ↔ *x* ∈ *B* | `ext x` |

:::{important} The elements of a set all have the same type
In Lean, a set is always a `Set α`: a set of natural numbers, of reals… The type comes first. `{x : ℕ | Even x}` is the set of even natural numbers, of type `Set ℕ`.
:::

## Building it

### 1 · Belonging

```lean
import Mathlib

example : (4 : ℕ) ∈ {x : ℕ | Even x} := by
  show Even 4
  use 2

example : (3 : ℕ) ∉ {x : ℕ | Even x} := by
  decide
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"To be an element is to satisfy the condition","etiqueta":"∈ · show · use · decide","idea":"*x* ∈ {*x* ∣ *p x*} simply means that *x* satisfies *p*. `show` makes it visible: the goal goes from “4 is in the set of even numbers” to “4 is even”.","notas":{"1":"The goal is the same, said another way: to belong to {*x* ∣ *x* is even} is to be even.","2":"And 4 is even because 4 = 2 + 2 (Chapter 9: `Even n` is ∃ *r*, *n* = *r* + *r*).","3":"`decide` checks that 3 isn't even: with specific numbers, the condition can be calculated."}},"archivo":"datos/trazas/16-sets-1.json"}
```

- `{x : ℕ | Even x}` reads “the set of natural numbers *x* such that *x* is even”. The vertical bar is the usual one: “such that”.
- Belonging to that set is the same as satisfying the condition. `show Even 4` doesn't change anything: it only states the goal in other words, and Lean checks that they're the same.
- `∉` is “doesn't belong to”: `3 ∉ S` is `¬ (3 ∈ S)`. With specific numbers and a condition that can be calculated, `decide` settles it.

### 2 · Being contained

:::{tip} Predict
If *A* ⊆ *B* means “every element of *A* is in *B*”, what will `intro` do with that goal?
:::

```lean
import Mathlib

example : {x : ℕ | x > 5} ⊆ {x : ℕ | x > 3} := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at *
  omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Let x be any element","etiqueta":"⊆ · intro · simp only","idea":"*A* ⊆ *B* is a “for every *x*, if *x* ∈ *A*, then *x* ∈ *B*”. `intro x hx` takes the element and the hypothesis; what's left is arithmetic.","notas":{"1":"An arbitrary element *x* and the hypothesis that it's in the first set. The goal: that it's in the second.","2":"The set disguise comes off: `hx : x > 5` and the goal `x > 3`.","3":"From *x* > 5 you get *x* > 3."}},"archivo":"datos/trazas/16-sets-2.json"}
```

- *A* ⊆ *B* is internally a ∀ and a →, so `intro x hx` does what it always does: “let *x* be any element, and suppose that *x* ∈ *A*”.
- After the `intro`, the panel shows `hx : x ∈ {x | x > 5}` and the goal `x ∈ {x | x > 3}`. The theorem `Set.mem_ofPred_eq` says that to belong to {*y* ∣ *p y*} is to satisfy *p*, and `simp only [...] at *` applies it everywhere.
- From there on nothing is left of the sets: `omega` closes the goal.
- The old name of that theorem, `Set.mem_setOf_eq`, still works, but Lean warns you that it's deprecated and suggests the new one.

### 3 · Intersection and union

```lean
import Mathlib

example (A B : Set ℕ) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.1

example (A B : Set ℕ) : A ⊆ A ∪ B := by
  intro x hx
  left
  exact hx
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"∩ is “and”, ∪ is “or”","etiqueta":"∩ · ∪ · .1 · left","idea":"An element of *A* ∩ *B* is in *A* and in *B*: from an “and” you get each half with `.1` and `.2`. To be in *A* ∪ *B* it's enough to be in one of them: you choose with `left` or `right`.","notas":{"1":"`hx : x ∈ A ∩ B`: *x* is in *A* and in *B*.","2":"The first half of the “and” is exactly what's being asked for.","3":"Now `hx : x ∈ A` and the goal `x ∈ A ∪ B`.","4":"To be in the union, being in *A* is enough: the left side of the “or”.","5":"And that's `hx`."}},"archivo":"datos/trazas/16-sets-3.json"}
```

- `x ∈ A ∩ B` is, by definition, `x ∈ A ∧ x ∈ B`. That's why `hx.1` is the proof of `x ∈ A` and `hx.2` the proof of `x ∈ B`, as with any “and” (Chapter 6).
- `x ∈ A ∪ B` is `x ∈ A ∨ x ∈ B`, and to prove an “or” you choose a side (Chapter 7).
- *A* and *B* are arbitrary sets of natural numbers: the proof doesn't look at what elements they have. It works just as well for any type.

### 4 · Being equal: `ext`

Two sets are equal if they have the same elements. This is the **principle of extensionality**, and in Lean you use it with `ext`: it takes an arbitrary element and asks you to prove that it's in one if and only if it's in the other.

```lean
import Mathlib

example (A B : Set ℕ) : A ∩ B = B ∩ A := by
  ext x
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨hb, ha⟩
  · rintro ⟨hb, ha⟩
    exact ⟨ha, hb⟩
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Same elements, same set","etiqueta":"ext · constructor · rintro","idea":"`ext x` turns the equality of sets into an “if and only if” about an element *x*. Each direction is an “and” that you take apart and put back together the other way around.","notas":{"1":"The goal becomes `x ∈ A ∩ B ↔ x ∈ B ∩ A`.","2":"A ↔ is two implications: one goal for each direction.","3":"You assume *x* ∈ *A* ∩ *B* and take it apart: `ha : x ∈ A`, `hb : x ∈ B`.","4":"You put the “and” together in the other order.","5":"The opposite direction works the same way.","6":"And the equality is proved."}},"archivo":"datos/trazas/16-sets-4.json"}
```

- `ext x` is the tactic for extensionality. Its theorem, `Set.ext`, says: if for every *x*, *x* ∈ *A* ↔ *x* ∈ *B*, then *A* = *B*.
- After `ext x`, the equality of sets has turned into an “if and only if”, and `constructor` splits it into its two implications.
- Each direction is the commutativity of “and”: it's the same proof as `p ∧ q → q ∧ p` in Chapter 6.
- Almost every equality of sets is proved this way: `ext x` and logic.

::::{div}
:class: afondo
### 5 · De Morgan, and what a set is in Lean

De Morgan's laws from logic (Chapter 8) have their version for sets: the complement of a union is the intersection of the complements.

```lean
import Mathlib

example (A B : Set ℕ) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  push Not
  rfl

example (A B : Set ℕ) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  exact Set.compl_union A B

#print Set
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"De Morgan for sets","etiqueta":"in depth · ext · simp only · push Not · Set","idea":"After `ext x` and taking off the set disguise, the goal is De Morgan in logic: ¬(*p* ∨ *q*) ↔ ¬*p* ∧ ¬*q*. Mathlib already has it proved as `Set.compl_union`.","notas":{"1":"The goal: *x* ∈ (*A* ∪ *B*)ᶜ ↔ *x* ∈ *A*ᶜ ∩ *B*ᶜ.","2":"Each symbol is translated: `¬(x ∈ A ∨ x ∈ B) ↔ x ∉ A ∧ x ∉ B`. Now it's pure logic.","3":"The negation goes inside the “or” and turns it into an “and”: both sides become identical.","4":"And identical things are closed with `rfl`.","5":"The same in one line, with the theorem from Mathlib (`exact?` finds it)."}},"archivo":"datos/trazas/16-sets-5.json"}
```

`simp only` with three theorems translates the set symbols into logic: `Set.mem_compl_iff` (being in the complement is not being in the set), `Set.mem_union` (being in the union is being in one or the other) and `Set.mem_inter_iff` (being in the intersection is being in both). Then `push Not` does the logical De Morgan.

The theorem in Mathlib is called `Set.compl_union`, and you don't need to know the name to find it: `exact?` searches for it and suggests `exact Set.compl_union A B`. We'll take a closer look in Chapter 20.

And what is a set, internally? `#print Set` answers: a structure with a single field, `Set.Mem : α → Prop`. In other words, a set is a property in a wrapper: the set of even numbers is nothing more than the property “being even”, stored in a box. That's why belonging is satisfying the property, and that's why every proof in this chapter ends up being logic. (In earlier versions of Mathlib, `Set α` was `α → Prop` directly, with no box; the idea is the same.)
::::

:::{admonition} The same idea in three languages
:class: seealso
*A* ∩ *B* ⊆ *A* (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
example (A B : Set ℕ) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.1
```

```coq
(* Rocq (Coq) *)
Require Import Ensembles.
Lemma inter_sub : forall (U : Type) (A B : Ensemble U),
  Included U (Intersection U A B) A.
Proof.
  intros U A B x h.
  destruct h as [x ha hb].
  exact ha.
Qed.
```

```isabelle
(* Isabelle *)
lemma inter_sub: "A \<inter> B \<subseteq> A"
  apply (rule subsetI)
  apply (erule IntE)
  apply assumption
  done
```

All three do the same thing: take an element of the intersection, split it into its two memberships and keep the first one. In Rocq, the sets in the standard library are called `Ensemble` and the intersection is an inductive type, so you take it apart with `destruct`. In Isabelle, `subsetI` takes the element and `IntE` splits the intersection; in the file you write `\<inter>` and `\<subseteq>`, which the editor shows as ∩ and ⊆.
:::

## Connections

- Every set operation is a connective from Part II: ∩ is ∧ (Chapter 6), ∪ is ∨ (Chapter 7), the complement is ¬ (Chapter 8), ⊆ is ∀ and → (Chapter 9).
- Extensionality (`ext`) works for functions too: two functions are equal if they give the same result at every point. It will be back in Chapter 17.
- `ZMod 5` from Chapter 15 is a type with five elements; sets are something else: subsets of a type. The difference between types and sets comes back in Part V.

## What is still missing

A function takes each element of one set to an element of another. When do no two elements go to the same place? When does it reach every element of the target set? And when does it have an inverse? These are the injective, surjective and bijective functions, and you prove things about them with everything we already have. We'll see it in **Functions: injective and surjective**.

## Exercises

1. **Multiples of 3.** Prove `(6 : ℕ) ∈ {x : ℕ | 3 ∣ x}`.

2. **With reals.** Prove `{x : ℝ | x > 2} ⊆ {x : ℝ | x > 0}`. Which tactic closes the goal at the end?

3. **Inside the union.** Prove `A ∩ B ⊆ A ∪ B` for *A*, *B* of type `Set ℕ`.

4. **Union is commutative.** Prove `A ∪ B = B ∪ A` with `ext x`.

5. **Contained.** With `h : A ⊆ B`, prove `A ∩ B = A`. Hint: in one direction, `hx.1`; in the other, `⟨hx, h hx⟩`.

6. **It doesn't belong.** Prove `(7 : ℕ) ∉ {x : ℕ | Even x}`.

::::{div}
:class: afondo
7. **The distributive property.** Prove `A ∩ (B ∪ C) = A ∩ B ∪ A ∩ C` with `ext x`, `simp only [Set.mem_inter_iff, Set.mem_union]` and `tauto`. Then look up the name of the theorem with `exact?`.

8. **The complement.** Prove `x ∈ Aᶜ ↔ x ∉ A` with `rfl`. Why is `rfl` enough?
::::

## Answers

1. `use 2`: 6 = 3 · 2.
2. ```lean
   example : {x : ℝ | x > 2} ⊆ {x : ℝ | x > 0} := by
     intro x hx
     simp only [Set.mem_ofPred_eq] at *
     linarith
   ```
   `linarith`, because `omega` doesn't work with reals.
3. `intro x hx`, `left`, `exact hx.1`.
4. ```lean
   example (A B : Set ℕ) : A ∪ B = B ∪ A := by
     ext x
     constructor
     · rintro (ha | hb)
       · right; exact ha
       · left; exact hb
     · rintro (hb | ha)
       · right; exact hb
       · left; exact ha
   ```
5. ```lean
   example (A B : Set ℕ) (h : A ⊆ B) : A ∩ B = A := by
     ext x
     constructor
     · intro hx
       exact hx.1
     · intro hx
       exact ⟨hx, h hx⟩
   ```
   `h hx` applies the inclusion to the element: from *x* ∈ *A* it gets *x* ∈ *B*. (On one line: `Set.inter_eq_left.mpr h`.)
6. `decide`.

::::{div}
:class: afondo
7. It works with `ext x`, `simp only [...]` and `tauto`. `exact?` suggests `exact Set.inter_union_distrib_left A B C`.
8. Because it's the definition: being in the complement is, literally, not being in *A*. The two expressions are the same internally, and `rfl` checks it.
::::
