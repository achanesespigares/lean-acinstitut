---
title: Searching in Mathlib
subtitle: exact?, apply? and the art of guessing what a theorem is called
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

In the previous chapters, names like `sq_nonneg`, `abs_mul`, `add_le_add` or `hasDerivAt_pow` kept appearing. Each one is a theorem from Mathlib, and each time it seemed you had to know it by heart.

You don't. Mathlib is huge: in the version this book uses, about 180,000 theorems written by hand, spread over more than 8,700 files. Nobody knows them all. What you do learn is to **find them**, just as in class nobody knows the page number of every property, but you know where to look for it and you recognize it as soon as you see it.

## The question

If I know what I want to prove, but not the name of the theorem that says it, how do I find it? Can Lean look for it for me? And is there some way to guess the name without searching?

## The idea

There are three ways, and you use all three:

| Way | What you do | Tool |
|---|---|---|
| Let Lean search | You write the goal and ask it to find the theorem | `exact?`, `apply?`, `simp?`, `rw?` |
| Guess the name | You read the statement as a sentence and translate it into a name | Mathlib's naming rules, and `#check` to verify |
| Search outside Lean | You type the form or a sentence into a web search engine | Loogle, LeanSearch |

:::{important} You search for a theorem by its form
Lean doesn't understand “the commutative property”. What it understands is a form: `a + b = b + a`. That's why a search always starts the same way: writing **the exact goal** you want to prove, with its hypotheses. From there, Lean (or you) looks for a theorem that has that form.
:::

## Building it

### 1 · `exact?`: letting Lean search

:::{tip} Predict
To prove `a + b = b + a` with natural numbers, which theorem do you think Lean will find? And what do you think it will be called?
:::

```lean
import Mathlib

example (a b : ℕ) : a + b = b + a := by
  exact?

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact?

example (a b c d : ℝ) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  exact?
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Lean looks for the theorem","etiqueta":"exact? · Try this","idea":"`exact?` goes through Mathlib looking for a theorem that, with the hypotheses available, gives **exactly** the goal. When it finds one, it closes the goal and writes in the messages the line `exact …`, which you can copy in its place.","notas":{"1":"It finds the commutativity of addition for natural numbers: `exact Nat.add_comm a b`.","2":"A product of nonnegative numbers is nonnegative: `exact Left.mul_nonneg ha hb`. It uses both hypotheses.","3":"The two inequalities are added together: `exact add_le_add h1 h2`."}},"archivo":"datos/trazas/20-searching-1.json"}
```

- `exact?` doesn't guess: it **searches**. It tries the theorems in Mathlib whose conclusion can fit the goal and checks whether the hypotheses you have are enough.
- When it finds one, it writes `Try this: exact …`. The usual thing is to **copy that line in place of `exact?`**: that way the proof is written down, you understand it when you read it and it's checked instantly, without searching again.
- The name it suggests isn't always the best-known one. For the product it found `Left.mul_nonneg`, although `mul_nonneg` also exists and says the same thing. Either one works.
- Searching has a cost: each `exact?` takes a few seconds, because it has a huge library to go through. Another reason to copy the suggestion.

### 2 · `apply?`, `simp?` and `rw?`

`exact?` has siblings. They all end in `?`, and they all do the same thing: the job of the tactic without the question mark, plus a message that tells you how they did it.

```lean
import Mathlib

example (a b : ℝ) (hab : a < b) : a < (a + b) / 2 := by
  apply?

example (a : ℕ) : a + 0 = a := by
  simp?
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The siblings of exact?","etiqueta":"apply? · simp?","idea":"`apply?` looks for theorems whose conclusion fits the goal, even if they leave things to prove. `simp?` simplifies like `simp` and says which rules it used, so you can write a `simp only` with just those.","notas":{"1":"A number less than another is less than the average of the two. `apply?` finds `exact left_lt_add_div_two.mpr hab`: the theorem is an “if and only if”, and `.mpr` uses the implication from right to left.","2":"`simp?` closes the goal with a single rule and tells you which: `simp only [add_zero]`."}},"archivo":"datos/trazas/20-searching-2.json"}
```

- `apply?` is more generous than `exact?`: if no theorem closes the goal, it suggests the ones that **reduce** it to other, simpler goals. Here it found one that closes it.
- `left_lt_add_div_two` is an “if and only if”: *a* < (*a* + *b*)/2 ↔ *a* < *b*. An “if and only if” is two implications: `.mp` goes from left to right (it already appeared in Chapter 12, with `Nat.dvd_add_right`) and `.mpr` from right to left. Here, from *a* < *b* you get the other one.
- `simp?` is very useful when you don't want a proof to depend on `simp`'s entire set of rules, which changes from one version of Mathlib to the next. `simp only [add_zero]` does the same and is stable.
- `rw?` looks for equalities to rewrite the goal with. For `b + a = 7` with `h : a + b = 7`, one of its first suggestions is `rw [Nat.add_comm]`, which leaves `a + b = 7`, exactly `h`. But it suggests many more (about twenty), and choosing is up to you.

### 3 · You can read the names

A name in Mathlib isn't an arbitrary label: **it's the statement read out loud**, with some fixed abbreviations. If you know the abbreviations, you can guess the name before you search for it, and check it with `#check`.

| Abbreviation | It means | Abbreviation | It means |
|---|---|---|---|
| `add`, `mul`, `sub`, `div` | +, ·, −, / | `le`, `lt` | ≤, < |
| `sq`, `pow` | square, power | `pos`, `nonneg` | > 0, ≥ 0 |
| `abs` | absolute value | `comm`, `assoc` | commutative, associative |
| `two`, `one`, `zero` | 2, 1, 0 | `of` | “from” |

```lean
import Mathlib

#check mul_comm
#check add_le_add
#check sq_nonneg
#check abs_mul
#check two_mul
#check le_of_lt
#check lt_of_le_of_lt
#check Nat.Prime.two_le
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The name is the statement","etiqueta":"#check · names in Mathlib","idea":"You read each name from left to right and it tells you what the theorem states. What comes before `of` is the conclusion; what comes after it, the hypotheses.","notas":{"1":"*mul comm*: the product is commutative, *a* · *b* = *b* · *a*.","2":"*add le add*: one sum ≤ another sum, if each term is ≤ its counterpart (`h₁`, `h₂`).","3":"*sq nonneg*: the square is nonnegative, 0 ≤ *a*².","4":"*abs mul*: the absolute value of a product, |*a* · *b*| = |*a*| · |*b*|.","5":"*two mul*: two times something, 2 · *n* = *n* + *n*. The name describes the left side.","6":"*le of lt*: ≤ from <. The hypothesis goes after `of`.","7":"*lt of le of lt*: < from a ≤ and a <, chained together.","8":"The name has `Nat.Prime` in front: it's a theorem about primes. If `hp : p.Prime`, you can write `hp.two_le`."}},"archivo":"datos/trazas/20-searching-3.json"}
```

- What goes between braces and brackets, such as `{α : Type u_1}` or `[Preorder α]`, is data that Lean fills in by itself: the type of the numbers and its properties. To read a theorem, for now you only need what comes after: the hypotheses in parentheses and the conclusion at the end.
- The name describes **the conclusion**, and sometimes only its left side: `two_mul` is 2 · *n* = …, and `abs_mul` is |*a* · *b*| = ….
- `of` separates the conclusion from the hypotheses: `le_of_lt` is “≤ from <”. It's the opposite order from the board, where you write the hypothesis first.
- `Nat.Prime.two_le` lives in a “namespace”, `Nat.Prime`. That's why, if `hp : p.Prime`, Lean understands `hp.two_le`: it looks for `two_le` in the namespace of the type of `hp`. It's the dot notation of `h.1` and `h.2` (Chapter 6), and of `hp.one_lt` (Chapter 12).

### 4 · Guess and check

With the naming rules, often you don't need to search: you guess the name, you write it, and Lean says whether it's correct. If it isn't, the error tells you right away, and then you do search.

```lean
import Mathlib

example (x y : ℝ) : 0 ≤ (x - y) ^ 2 := by
  exact sq_nonneg (x - y)

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact mul_pos ha hb

example (p : ℕ) (hp : p.Prime) : 2 ≤ p := by
  exact hp.two_le

example (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  exact mul_le_mul_of_nonneg_right h hc
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Guessing the name","etiqueta":"sq_nonneg · mul_pos · dot notation","idea":"You read the goal as a sentence and translate it into a name: “square nonnegative” is `sq_nonneg`, “product positive” is `mul_pos`. If the name exists and fits, the goal is closed.","notas":{"1":"*sq nonneg*, applied to *x* − *y*: 0 ≤ (*x* − *y*)².","2":"*mul pos*: a product of positives, with the two hypotheses.","3":"Dot notation: `hp.two_le` is `Nat.Prime.two_le hp`.","4":"A long name, which you can read in full: *mul le mul of nonneg right*. Product ≤ product, from a nonnegative factor on the right (*c*)."}},"archivo":"datos/trazas/20-searching-4.json"}
```

- `sq_nonneg` works for any square: you give it the expression, here `x - y`, and it returns 0 ≤ (*x* − *y*)².
- `mul_pos` asks for two proofs, one for each factor. If you give the hypotheses in a different order, Lean complains: the order is the one in the statement, *a* first.
- `mul_le_mul_of_nonneg_right` looks impossible to remember, but you can simply read it: *mul le mul* (one product ≤ another), *of nonneg* (from something nonnegative), *right* (the common factor is on the right). `exact?` can find it for you, and the name already tells you what it does.

### 5 · Searching outside Lean

Sometimes you don't even know how to write the goal, or you want to see what there is on a topic. For that there are two free web search engines:

- **[Loogle](https://loogle.lean-lang.org/)** searches by form. It accepts names of functions (`Real.sin`), pieces of a name in quotes (`"differ"`), forms with blanks (`_ * (_ ^ _)`) and the conclusion you're looking for, with `⊢` in front. You combine filters by separating them with commas.
- **[LeanSearch](https://leansearch.net/)** searches in natural language: you type a sentence, such as “the square of a real number is nonnegative”, and it suggests theorems.

You can also use both from inside Lean, with `#loogle` and `#leansearch` (they come with Mathlib), but they need an internet connection. The viewers in this book are generated offline, so they don't use them.

::::{div}
:class: afondo
### 6 · When `exact?` finds nothing

`exact?` only finds theorems that give the goal **as is**. If the goal is a combination that nobody has written as a theorem, it fails, even if it's easy.

```lean
import Mathlib

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b + 1 := by
  exact?

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b + 1 := by
  have h := mul_pos ha hb
  linarith

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b + 1 := by
  positivity
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"When the search fails","etiqueta":"in depth · exact? · have · positivity","idea":"No theorem in Mathlib says “0 < *a* · *b* + 1” as is. The way out is to split the goal: first 0 < *a* · *b*, which is a theorem, and then let `linarith` add 1. Or use a tactic that reasons by form, `positivity`.","espera_error":true,"notas":{"1":"`exact?` doesn't find any theorem with that form, and says so with an error.","2":"You look for the piece that does exist: 0 < *a* · *b*, which is `mul_pos`.","3":"With `h : 0 < a * b`, adding 1 is linear arithmetic.","4":"`positivity` looks at the form: a product of positives, plus 1, is positive."}},"archivo":"datos/trazas/20-searching-5.json"}
```

The error from `exact?` doesn't mean the goal is hard. It means that **there is no theorem with that exact form**. The strategy is the one you'd use in class: split the problem into pieces that are known theorems. Here, 0 < *a* · *b* is `mul_pos`, and what's left is adding 1, which `linarith` does on its own.

Another way out is the tactic `hint`, which tries several automatic tactics at once and says which ones close the goal, marked with 🎉. With this goal, `hint` answers that `finiteness` closes it, and that `field_simp` and `norm_num` leave it as it was. It isn't the answer you'd expect, but it's honest: `hint` doesn't reason, it only tries.

When you use a theorem, you can also read its full version with `#check @`, which shows all the arguments, including the ones Lean fills in by itself:

```lean
-- #check @mul_le_mul
@mul_le_mul : ∀ {α : Type u_1} [inst : Mul α] [inst_1 : Zero α] [inst_2 : Preorder α]
  {a b c d : α} [PosMulMono α] [MulPosMono α],
  a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d
```

You read it in three parts. Between braces, `{α}` and `{a b c d}`: what Lean infers from the goal. Between brackets, `[Mul α]`, `[Preorder α]`…: the properties the type of numbers must have (that you can multiply them, order them…), all of which hold in ℝ. And after the comma, the statement: four hypotheses separated by arrows and the conclusion at the end. With four hypotheses, `mul_le_mul` asks for four proofs, in that order.
::::

:::{admonition} The same idea in three languages
:class: seealso
Searching for the commutative property of addition by its form, `_ + _ = _ + _`, with each system's own search tool (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: looks for a theorem that gives the goal as is
example (a b : ℕ) : a + b = b + a := by
  exact?   -- Try this: exact Nat.add_comm a b
```

```coq
(* Rocq (Coq): lists the theorems with that form *)
Require Import Arith.
Search (_ + _ = _ + _) inside Nat.
(* Nat.add_comm: forall n m : nat, n + m = m + n
   … and ten more *)
```

```isabelle
(* Isabelle: lists the theorems with that form and “comm” in the name *)
find_theorems "_ + _ = _ + _" name: comm
(* found 18 theorem(s): …
   Groups.ab_semigroup_add_class.add.commute: ?a + ?b = ?b + ?a … *)
```

All three search by form, with `_` as a blank. The difference is in what they do with what they find. Lean's `exact?` picks one that closes the goal and suggests it; Rocq's `Search` and Isabelle's `find_theorems` **list** all the ones with that form, and you choose. In Rocq, `inside Nat` limits the search to theorems about natural numbers; in Isabelle, `name: comm` requires the name to contain “comm”. The names are similar: `Nat.add_comm` in Rocq and in Lean, `add.commute` in Isabelle.
:::

## Connections

- All the theorems used in Chapters 12 to 19 (`sq_nonneg`, `abs_mul`, `add_le_add`, `hasDerivAt_pow`…) can be found with `exact?` or guessed with the naming rules.
- Dot notation, `hp.two_le`, is the one in `h.1` (Chapter 6) and `hp.one_lt` (Chapter 12): Lean looks for the theorem in the namespace of the type of the hypothesis.
- The `.mpr` in `left_lt_add_div_two.mpr` is one half of an “if and only if”, like `.mp` in Chapter 12.
- When `exact?` fails, you go back to the tactics that reason by form: `linarith` and `positivity` (Chapter 13).

## What is still missing

`exact?` found `Nat.add_comm a b` and used it as a proof of `a + b = b + a`. But what exactly is a proof to Lean? What you write after `exact` isn't a tactic: it's a **term**, an object, like a number or a function. `Nat.add_comm a b` is an object whose type is `a + b = b + a`. So is a statement a type, and its proof an object of that type? Exactly. That's the central idea of Lean, and the one in the next chapter: **Propositions as types**.

## Exercises

1. **Another name.** Use `exact?` to prove `a * b = b * a` with *a* and *b* real. What name does it suggest? Does `mul_comm a b` work too?

2. **A square.** Without searching, prove `0 ≤ (a + b) ^ 2` with *a* and *b* real. What is the theorem called?

3. **Adding inequalities.** Without `exact?`, prove `a + c ≤ b + d` from `h1 : a ≤ b` and `h2 : c ≤ d`.

4. **The rules simp uses.** Use `simp?` on `a * 1 = a`, with *a* real. Which rule does it say it used?

5. **From < to ≤.** Guess the name of the theorem that gives `a ≤ b` from `h : a < b`, and use it.

6. **Doubling.** Guess the name of the theorem that says `2 * n = n + n`, and use it with *n* natural.

::::{div}
:class: afondo
7. **A positive sum.** `exact?` finds nothing for `0 < a ^ 2 + b ^ 2 + 1`, with *a* and *b* real. Prove it in two ways: with `positivity`, and by splitting it into pieces with `sq_nonneg` and `linarith`.

8. **Reading a theorem.** Using what `#check @mul_le_mul` says (section 6), prove `a * c ≤ b * d` from `h1 : a ≤ b`, `h2 : c ≤ d`, `hc : 0 ≤ c` and `hb : 0 ≤ b`. In what order do the proofs go?
::::

## Answers

1. `exact?` suggests `exact mul_comm' a b`. `mul_comm a b` works too: Mathlib sometimes has several theorems with the same statement, and `exact?` gives the first one it finds.
2. *sq nonneg*: `exact sq_nonneg (a + b)`.
3. *add le add*: `exact add_le_add h1 h2`.
4. `simp only [mul_one]`: *mul one*, multiplying by one.
5. *le of lt*: `exact le_of_lt h`. With dot notation, `exact h.le` works too.
6. *two mul*: `exact two_mul n`.

::::{div}
:class: afondo
7. The two ways:
   ```lean
   example (a b : ℝ) : 0 < a ^ 2 + b ^ 2 + 1 := by
     positivity

   example (a b : ℝ) : 0 < a ^ 2 + b ^ 2 + 1 := by
     have h1 := sq_nonneg a
     have h2 := sq_nonneg b
     linarith
   ```
8. In the order of the statement, after the comma: first *a* ≤ *b*, then *c* ≤ *d*, then 0 ≤ *c* and finally 0 ≤ *b*:
   ```lean
   example (a b c d : ℝ) (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
       a * c ≤ b * d := by
     exact mul_le_mul h1 h2 hc hb
   ```
::::
