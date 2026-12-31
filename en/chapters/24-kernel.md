---
title: The kernel and the axioms
subtitle: Who really checks the proofs, and what they rest on
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Throughout the book, `#print axioms` has been dropping names: `sorryAx` in Chapter 3, `Classical.choice` in Chapter 7, `propext` and a `native_decide` axiom in Chapter 23. And Chapter 23 said that tactics build a term that “the kernel checks”.

This chapter answers the two questions that are left. Who is this kernel, and why trust it? And what are those axioms, why are there so few, and why does it matter which ones each proof uses?

## The question

If tactics can have bugs, why trust a Lean proof? What does everything Lean proves rest on, in the end?

## The idea

Lean is built in two layers. On top, everything that helps you write proofs: tactics, `simp`, `omega`, Mathlib, the editor. Underneath, a small program, the **kernel**, which does only one thing: check that each term has the type it says it has. If a tactic makes a mistake, the kernel rejects the term. This is the **de Bruijn criterion**: you don't trust the tactics, you trust a small checker that people can review.

And the kernel starts from a few basic rules (those of type theory) plus **three axioms**:

| Axiom | What it says | What it's for |
|---|---|---|
| `propext` | two equivalent propositions are equal: (*a* ↔ *b*) → *a* = *b* | rewriting with “if and only if”, as `simp` does |
| `Quot.sound` | in a quotient, related elements are equal | quotients, and `funext` comes from it (two functions that are equal at every point are equal) |
| `Classical.choice` | from a nonempty type you can take an element | classical logic: excluded middle, “strong” proof by contradiction |

:::{important} `#print axioms` is the certificate
You can audit any theorem with `#print axioms`: it says exactly which axioms it uses, following every dependency all the way down. If anything appears other than the three in the table (a `sorryAx`, a made-up axiom, the `native_decide` one), the proof depends on something more than Lean.
:::

## Building it

### 1 · Which axioms each proof uses

:::{tip} Predict
`2 + 2 = 4` is proved with `rfl`, by calculating. Do you think it needs any axioms?
:::

```lean
import Mathlib

theorem t1 : 2 + 2 = 4 := rfl
theorem t2 (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem t3 (p : Prop) : p ∨ ¬p := Classical.em p
theorem t4 (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : f = g := funext h

#print axioms t1
#print axioms t2
#print axioms t3
#print axioms t4
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Auditing a proof","etiqueta":"#print axioms","idea":"Every theorem carries with it the axioms of everything it uses, all the way down. Calculating doesn't need any; the “if and only if” turned into an equality needs `propext`; excluded middle needs all three; function extensionality needs `Quot.sound`.","notas":{"1":"Calculating 2 + 2 needs no axioms: the kernel does the addition.","2":"Turning *p* ↔ *q* into *p* = *q* is exactly the axiom `propext`.","3":"Excluded middle is a theorem, but its proof uses all three axioms, `Classical.choice` among them.","4":"`funext` is a theorem in Lean that rests on `Quot.sound`."}},"archivo":"datos/trazas/24-kernel-1.json"}
```

- Most of the proofs in the book use one or more of the three axioms, and that's normal: they're Lean's own, and the whole community accepts them. What you have to watch for is **what isn't on the list**.
- `t1` doesn't depend on any axioms. Many calculations, and many proofs in logic, can be done this way: with nothing but the kernel's rules.
- `funext` isn't an axiom in Lean but a theorem, proved from `Quot.sound`. That's why `t4` shows `Quot.sound`.

### 2 · The three axioms, up close

```lean
import Mathlib

#check @propext
#check @Quot.sound
#check @Classical.choice
#print axioms funext
#print axioms Classical.em
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Three axioms, and nothing else","etiqueta":"propext · Quot.sound · Classical.choice","idea":"Lean's three axioms, with their statements. The third is the strongest: it turns a proof that a type **isn't empty** into a specific **element**, without saying which one. All of classical logic comes from it.","notas":{"1":"If *a* ↔ *b*, then *a* = *b*: equivalent propositions are the same one.","2":"If *a* and *b* are related by *r*, their classes in the quotient are equal.","3":"From `Nonempty α` (there is some element) it takes an element of α. It doesn't say which one: it chooses it.","4":"`funext` only needs `Quot.sound`.","5":"Excluded middle needs all three: that's Diaconescu's theorem, which deduces *p* ∨ ¬*p* from choice."}},"archivo":"datos/trazas/24-kernel-2.json"}
```

- `propext` and `Quot.sound` are “harmless” axioms: hardly anyone disputes them, and they make equality behave the way it does in mathematics.
- `Classical.choice` is the one that separates **classical** logic from **constructive** logic. It says: if you know there is some element, you can have one. But the proof of `Nonempty α` doesn't say which, so the element it returns is a choice that nobody can calculate.
- `Classical.em`, excluded middle (*p* ∨ ¬*p* for any *p*), isn't an axiom in Lean: it's deduced from the three. That's Diaconescu's theorem.

### 3 · Classical and constructive

In Chapter 8, we used proof by contradiction without a second thought. But there are two directions, and they aren't equal: from *p* you get ¬¬*p* without any axioms; from ¬¬*p* you get *p* only with classical logic.

```lean
import Mathlib

theorem t6 (p : Prop) (h : p) : ¬¬p := by
  intro hn
  exact hn h

#print axioms t6

theorem t5 (p : Prop) (h : ¬¬p) : p := by
  by_contra hn
  exact h hn

#print axioms t5
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Two directions, two logics","etiqueta":"constructive · classical · by_contra","idea":"*p* → ¬¬*p* is constructive: with a proof of *p*, you refute any refutation of *p*. ¬¬*p* → *p* is classical: knowing that *p* isn't impossible doesn't give you a proof of *p*, and you need `Classical.choice`.","notas":{"1":"¬¬*p* is ¬*p* → False: you assume `hn : ¬p`…","2":"…and it clashes with `h : p`. No axioms.","3":"In the messages, `t6` doesn't depend on anything. Now, `by_contra` assumes ¬*p*. For the goal *p*, this is already classical reasoning.","4":"The contradiction is the same, but `#print axioms t5` shows the three axioms: `by_contra` used excluded middle."}},"archivo":"datos/trazas/24-kernel-3.json"}
```

- The two proofs look very alike, but `#print axioms` tells them apart: `t6` doesn't depend on any axioms, and `t5` depends on `propext`, `Classical.choice` and `Quot.sound`.
- The difference is in `by_contra`. To prove *p* by assuming ¬*p*, you need to know that *p* ∨ ¬*p*, and that's excluded middle. In `t6`, on the other hand, the goal was already a negation, and `intro` is enough.
- Mathlib uses classical logic without any qualms (`Nat.exists_infinite_primes`, for example, depends on the three axioms). The distinction matters to anyone who wants **constructive** proofs, the kind you can extract an algorithm from.

### 4 · Cheating: `axiom` and `sorry`

`axiom` lets you declare anything at all as an axiom. The kernel accepts it, no questions asked: an axiom is, precisely, something you don't prove. That's why `#print axioms` is so important.

```lean
import Mathlib

axiom cheat : False

theorem two : 1 = 2 := cheat.elim

#print axioms two

theorem pending : 1 = 2 := by
  sorry

#print axioms pending
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"What #print axioms gives away","etiqueta":"axiom · sorry · sorryAx","idea":"With one false axiom, you can prove anything, even 1 = 2. The kernel can't prevent it: axioms aren't checked. But `#print axioms` always gives it away, just as it gives away a `sorry`.","notas":{"1":"In the messages: `two` depends on `cheat`. Now, `sorry` covers up the goal without proving it, and Lean warns you: “declaration uses `sorry`”. And `#print axioms pending` shows `sorryAx`: under the hood, `sorry` is just one more axiom."}},"archivo":"datos/trazas/24-kernel-4.json"}
```

- `cheat.elim` turns the “proof” of False into a proof of anything (Chapter 21). With a single false axiom, everything can be proved, and the whole system becomes useless.
- `sorry` is the same thing under another name: internally it uses the axiom `sorryAx`, which says “I accept this without proof”. Lean gives you a warning, and `#print axioms` leaves it in plain sight.
- That's why, to trust a theorem someone else wrote, you do two things: read the statement carefully and look at `#print axioms`. If only `propext`, `Quot.sound` and `Classical.choice` appear, the proof rests on Lean and nothing else.

::::{div}
:class: afondo
### 5 · The kernel calculates, and it isn't alone

```lean
import Mathlib

theorem big : 123456789 * 987654321 = 121932631112635269 := rfl

#print axioms big
#reduce (fun x => x + 2) 3
#print propext
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"What the kernel does","etiqueta":"in depth · kernel · rfl · definitional equality","idea":"The kernel checks types, and to do that it sometimes has to **calculate**: to accept `rfl` as a proof of 123456789 · 987654321 = 121932631112635269, it multiplies the two numbers and compares. Without any axioms.","notas":{"1":"The product is correct, and `rfl` is enough: the kernel does the multiplication. No axioms.","2":"`#reduce` calculates all the way down, as the kernel would: applying the function to 3 gives 5.","3":"`propext` is an `axiom`: a constant with a type and no proof. The kernel accepts it as it is."}},"archivo":"datos/trazas/24-kernel-5.json"}
```

**The kernel calculates.** To check that `rfl` proves `123456789 * 987654321 = 121932631112635269`, the kernel has to see that the two sides are the same number, and to do that it multiplies. The multiplication is fast because the kernel has a special extension for natural numbers, with big-number arithmetic. The equality it checks this way is the same **definitional equality** as in Chapter 3 (*n* + 0 reduces to *n*) and in Chapter 21 (`2 + 2 = 4` and `2 + 2 = 2 + 2` are the same type): the kernel accepts two types as equal if, by calculating, they arrive at the same thing.

**An axiom is a constant without a proof.** `#print propext` answers `axiom propext : ∀ {a b : Prop}, (a ↔ b) → a = b`. The word `axiom` at the front is the difference from a `theorem`: there's a type, but there's no term. The kernel adds it to the environment without checking anything, and that's why the list has to stay short and well known.

**Other checkers.** If everything rests on the kernel, what if the kernel has a bug? The answer is to check the same proof with **another program, written by other people**. The installation of Lean 4.36.0 used in this book comes, alongside the `lean` executable, with an exporter (`leanexport`, which dumps the declarations to a file) and `nanoda_bin`, an independent type checker written in Rust. With them you can check `big` again, outside Lean:

```text
$ lean -o Proof.olean Proof.lean          # theorem four and theorem big
$ leanexport Proof -- four big > proof.ndjson
$ nanoda_bin cfg.json
Checked 52 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```

The 52 declarations are the two theorems and everything they need (the natural numbers, addition, multiplication, equality…). `nanoda` has checked them all without a type error; the final warning is only from its printer, which couldn't write out the list of axioms. If Lean's kernel had a flaw that let a false proof through, a second checker made independently would have to have **the same** flaw to miss it. It's the same idea as asking another laboratory to repeat an experiment.
::::

:::{admonition} The same idea in three languages
:class: seealso
“From ¬¬*p* you deduce *p*”, and what it rests on in each system (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: the proof needs Classical.choice
theorem t5 (p : Prop) (h : ¬¬p) : p := by
  by_contra hn
  exact h hn
#print axioms t5
-- 't5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```coq
(* Rocq (Coq): with nothing added, the logic is constructive *)
Lemma t6 (p : Prop) : p -> ~~p.
Proof. intros hp hn. exact (hn hp). Qed.
Print Assumptions t6.      (* Closed under the global context *)
Require Import Classical.
Lemma t5 (p : Prop) : ~~p -> p.
Proof. apply NNPP. Qed.
Print Assumptions t5.      (* Axioms: classic : forall P : Prop, P \/ ~ P *)
```

```isabelle
(* Isabelle/HOL: classical from the start *)
thm excluded_middle   (* ¬ ?P ∨ ?P *)
thm someI             (* ?P ?x ⟹ ?P (Eps ?P) *)
lemma t5: "\<not>\<not>p \<Longrightarrow> p" by blast
```

All three can prove it, but you see the price in different ways. Rocq, like Lean, is constructive at its base: `Print Assumptions` says that `t6` uses nothing, and that `t5` needs the axiom `classic` (excluded middle), which comes in when you load the `Classical` library. In Isabelle/HOL, classical logic is built in: excluded middle is just another theorem, and Hilbert's choice operator, `Eps` (the one in `someI`), is part of the basic rules. Lean is halfway between: constructive in the kernel, with `Classical.choice` always available, and `#print axioms` to see when it's used.
:::

## Connections

- `sorryAx` from Chapter 3, `Classical.choice` from Chapter 7 and the `native_decide` axiom from Chapter 23 are the axioms that `#print axioms` gives away.
- The proof by contradiction of Chapter 8 (`by_contra`) is classical; negation as a function (`intro` for ¬*p*) is constructive.
- The definitional equality of Chapter 3 and the types that are compared by calculating in Chapter 21 are the kernel's work.
- `False.elim` from Chapter 21 explains why a single false axiom ruins everything.

## What is still missing

Now we know who checks the proofs (the kernel) and who makes them (the tactics). Tactics aren't part of the kernel: they're programs written in Lean, which build terms. And if they're programs in Lean… can we write our own? A tactic that does, all at once, the sequence we repeat so many times? Yes, and that's the subject of **Your own tactics**, the last chapter before the projects.

## Exercises

1. **A calculation.** Prove `3 * 4 = 12` with `rfl`. What does `#print axioms` say?

2. **An “and” the other way around.** Prove, without tactics, `p ∧ q → q ∧ p`. Does it use any axioms?

3. **The axiom behind `funext`.** Which axiom does `funext` use, according to `#print axioms`?

4. **A contradiction.** Prove, without tactics, `¬(p ∧ ¬p)`. Is the proof constructive?

5. **The trail `sorry` leaves.** Which axiom does `#print axioms` show for a theorem that uses `sorry`?

6. **Classical or not.** Which of the two, *p* → ¬¬*p* or ¬¬*p* → *p*, can be proved without axioms? Why can't the other?

::::{div}
:class: afondo
7. **Almost excluded middle.** Prove, without tactics and without axioms, `¬¬(p ∨ ¬p)`. Check with `#print axioms` that it doesn't use any. Why doesn't this contradict the fact that *p* ∨ ¬*p* needs `Classical.choice`?

8. **The danger of a false axiom.** With `axiom cheat : False`, prove `2 = 3`. Also prove `2 ≠ 3` with `decide`. What does `#print axioms` say about each one?
::::

## Answers

1. `theorem e1 : 3 * 4 = 12 := rfl`. `#print axioms e1` answers `'e1' does not depend on any axioms`: it's a calculation.
2. `theorem e2 (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩`. It doesn't depend on any axioms.
3. `Quot.sound`: `'funext' depends on axioms: [Quot.sound]`.
4. `theorem e4 (p : Prop) : ¬(p ∧ ¬p) := fun ⟨hp, hnp⟩ => hnp hp`. Yes: it doesn't depend on any axioms. You take the pair apart and apply ¬*p* to *p*.
5. `sorryAx`.
6. *p* → ¬¬*p* can be proved without axioms (`t6`). ¬¬*p* → *p* needs excluded middle: knowing that *p* isn't impossible doesn't give you a proof of *p*.

::::{div}
:class: afondo
7. `theorem e7 (p : Prop) : ¬¬(p ∨ ¬p) := fun h => h (Or.inr (fun hp => h (Or.inl hp)))`, and `#print axioms e7` says that it doesn't depend on any. You assume `h : ¬(p ∨ ¬p)` and arrive at False: if you had *p*, `h (Or.inl hp)` would be False, so ¬*p*; but then `h (Or.inr …)` is False. It contradicts nothing: it proves that *p* ∨ ¬*p* **isn't impossible**, which is ¬¬(*p* ∨ ¬*p*). Getting from there to *p* ∨ ¬*p* is exactly eliminating the double negation, and that's the classical part.
8. `theorem a1 : 2 = 3 := cheat.elim` and `theorem a2 : 2 ≠ 3 := by decide`. `#print axioms a1` shows `[cheat]`; `#print axioms a2`, none. With the false axiom you can prove a statement and its negation at the same time: the system is inconsistent, and `#print axioms` gives it away.
::::
