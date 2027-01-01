---
title: What simp, omega and decide do
subtitle: Opening up the black boxes that close the goals
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

Since the early chapters, three tactics have been closing goals without explaining how: `simp`, `omega` and `decide`. You write one word and the goal disappears. They work so well that it's easy to forget they're doing something, and that sometimes they fail.

When they fail, understanding what they do internally is what lets you know what to do. And Chapter 22 left a question open: in `v[1]`, someone proved `1 < 3` without us asking. Who?

## The question

What exactly does each of these tactics do? Why does `omega` solve some things and not others? What ends up in the proof when we use them?

## The idea

Each one is a different **procedure**, with a territory of its own:

| Tactic | What it does | It works for | It doesn't work for |
|---|---|---|---|
| `decide` | **calculates** whether the statement is true | statements you can check by doing the calculation: 10 ∣ 1000, ∀ *n* < 10, … | anything with infinitely many cases: ∀ *n* : ℕ, … |
| `omega` | **solves** linear arithmetic with integers and natural numbers | adding, subtracting, multiplying by numbers, `/` and `%` by numbers | products of variables: *x* · *y* |
| `simp` | **rewrites** with a list of equalities (the ones marked `@[simp]`) until it can't go any further | simplifying: removing + 0, · 1, `[] ++ l`… | proving what doesn't reduce to something trivial |

:::{important} A tactic isn't magic: it's an algorithm that makes a proof
All three do the same thing you would do, systematically. And all three end the same way: they build a **term**, a proof object, which Lean's kernel checks. If the tactic has a bug, the kernel catches it. That's why you can trust them without knowing how they work internally, and that's why, when they fail, nothing serious happens: you just have to look for another way.
:::

## Building it

### 1 · `decide`: doing the calculation

:::{tip} Predict
`decide` checks `∀ n < 10, n * n ≠ 50` by trying the ten cases. What do you think will happen with `∀ n : ℕ, n * n ≠ 50`?
:::

```lean
import Mathlib

#eval decide (10 ∣ 1000)

example : 10 ∣ 1000 := by
  decide

example : ∀ n < 10, n * n ≠ 50 := by
  decide

example : ∀ n : ℕ, n * n ≠ 50 := by
  decide
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"To decide is to calculate","etiqueta":"decide · Decidable","espera_error":true,"idea":"`decide` works with **decidable** statements: the ones with a procedure that answers yes or no in a finite number of steps. Lean runs it, and if the result is `true`, the statement is proved.","notas":{"1":"The division 1000 ÷ 10 has remainder 0, so 10 divides 1000. `decide` does the calculation and proves it.","2":"There are only ten cases, from 0 to 9: `decide` tries them one by one. (*n*² = 50 has no integer solution.)","3":"With infinitely many cases there's no calculation to do: Lean doesn't find a procedure (`Decidable`) for that statement."}},"archivo":"datos/trazas/23-automation-1.json"}
```

- `#eval decide (10 ∣ 1000)` answers `true`. Behind every decidable statement there's a function that returns `true` or `false`, and `decide` runs it.
- What makes a statement decidable is having a `Decidable` **instance**: a registered procedure. Equalities and inequalities of natural numbers have one, and so do divisibility and bounded “for all” statements (`∀ n < 10`)… A “for all” over all the natural numbers doesn't.
- The error puts it like this: `failed to synthesize Decidable (∀ (n : ℕ), n * n ≠ 50)`. It doesn't mean the statement is false (it's true); it means there's no calculation to do. That's what the induction of Chapter 11 and the other tactics are for.

### 2 · `omega`: linear arithmetic

`omega` works in **Presburger arithmetic**: the arithmetic of natural numbers and integers with addition, subtraction, comparisons, and multiplication, division and remainder **by specific numbers**. In that territory it solves almost everything that comes up in practice. (Lean's documentation honestly warns that it isn't a complete decision procedure yet: it's missing two pieces of the original algorithm, the “dark and grey shadows”. In the problems in this book you won't notice.)

```lean
import Mathlib

example (x y : ℕ) (h : x + y ≤ 10) : x ≤ 10 := by
  omega

example (n : ℕ) (h : n % 4 = 3) : n % 2 = 1 := by
  omega

example (x : ℤ) : 2 * x ≠ 7 := by
  omega

example (x y : ℕ) (h : x ≤ y) : x * x ≤ y * y := by
  omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The territory of omega","etiqueta":"omega · Presburger","espera_error":true,"idea":"`omega` solves problems about integers and natural numbers made of sums, differences, comparisons and multiplications by numbers. Outside that territory, with *x* · *y*, it gives up, and shows why.","notas":{"1":"A sum of natural numbers: if *x* + *y* ≤ 10, *x* ≤ 10, because *y* ≥ 0.","2":"Remainders when you divide by specific numbers: if *n* has remainder 3 when divided by 4, it's odd.","3":"An even number is never 7: `omega` knows how to reason with divisibility between integers.","4":"*x* · *x* isn't linear. `omega` treats it as just another unknown, without knowing it's a square, and finds a “counterexample” that isn't one."}},"archivo":"datos/trazas/23-automation-2.json"}
```

- `omega` works with natural numbers and integers. It converts everything to integers (that's why `↑x` appears, the conversion arrow), turns the hypotheses and the negation of the goal into a system of linear inequalities, and looks for a contradiction.
- The error message is very informative. With *x* · *x* ≤ *y* · *y*, `omega` calls *x* · *x* `c` and *y* · *y* `d`, as if they were arbitrary numbers, and describes values that satisfy everything except the goal. It isn't a real counterexample: it's the best it can do without knowing how to multiply variables.
- To get past this you need another tool: `nlinarith` (Chapter 13) or the theorem `Nat.mul_le_mul h h`.

### 3 · `simp`: rewriting until it can't go any further

`simp` has a huge list of equalities marked with `@[simp]`: *a* + 0 = *a*, *a* · 1 = *a*, *b* · 0 = 0… It uses them as rewriting rules, always from left to right, until none of them can be applied anymore. If at the end the goal is `True`, it closes it.

```lean
import Mathlib

set_option trace.Meta.Tactic.simp.rewrite true in
example (a b : ℕ) : (a + 0) * 1 + b * 0 = a := by
  simp

example (a b : ℕ) : (a + 0) * 1 + b * 0 = a := by
  simp only [add_zero]
  simp only [mul_one]
  simp only [mul_zero]
  simp only [add_zero]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Rule by rule","etiqueta":"simp · @[simp] · simp only · trace","idea":"With the trace option, `simp` reports every rewrite it does: `add_zero`, `mul_one`, `mul_zero`, `add_zero` again and, at the end, `eq_self`, which changes *a* = *a* to `True`. The second example does the same by hand, one rule at a time.","notas":{"1":"`simp` applies its rules all the way. The messages show the five rewrites, in order.","2":"*a* + 0 → *a*: that leaves `a * 1 + b * 0 = a`.","3":"*a* · 1 → *a*: that leaves `a + b * 0 = a`.","4":"*b* · 0 → 0: that leaves `a + 0 = a`.","5":"*a* + 0 → *a*, and that leaves `a = a`, which `simp` closes on its own."}},"archivo":"datos/trazas/23-automation-3.json"}
```

- `set_option trace.Meta.Tactic.simp.rewrite true in` turns on a mode in which `simp` writes every rewrite: the rule with its priority (`add_zero:1000`; 1000 is the default priority), the piece before and the piece after (`a + 0 ==> a`). It's the best way to understand why `simp` leaves a goal the way it does.
- The last rule, `eq_self`, turns `a = a` into `True`. That's how `simp` closes goals: by reducing them to `True`.
- `simp only [rules]` uses only the rules you give it. It's what `simp?` suggests (Chapter 20), and what you should leave in your file: the proof doesn't change even if Mathlib adds or removes `@[simp]` rules.

### 4 · Teaching `simp` a new rule

`simp` only knows the rules marked `@[simp]`. If you define something new, it doesn't know what to do with it until you give it a rule.

```lean
import Mathlib

def double (n : ℕ) : ℕ := 2 * n

example : double 3 + double 0 = 6 := by
  simp

@[simp] theorem double_eq (n : ℕ) : double n = n + n := by
  unfold double
  omega

example : double 3 + double 0 = 6 := by
  simp
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"One more rule for simp","etiqueta":"@[simp] · unfold","espera_error":true,"idea":"`simp` doesn't unfold definitions on its own: without a rule for `double`, it gets nowhere. With `@[simp]`, the theorem `double_eq` becomes part of its list, and from that moment on `simp` knows how to rewrite `double n` as *n* + *n*.","notas":{"1":"`simp` knows nothing about `double`: “made no progress”.","2":"To prove the rule, you unfold the definition: `2 * n = n + n`.","3":"And that's linear arithmetic.","4":"Now `simp` uses `double_eq`: `3 + 3 + (0 + 0) = 6`, and finishes it off with its rules about numbers."}},"archivo":"datos/trazas/23-automation-4.json"}
```

- `@[simp]` in front of a theorem adds it to `simp`'s list. The rules have to go from the complicated to the simple: `double n = n + n` points the right way; the other way around, `simp` could end up going in circles.
- `unfold double` replaces `double` with its definition. That's what `simp` doesn't do by default.
- Not all of Mathlib's 180,000 or so theorems (Chapter 20) are `simp` rules: only the ones someone has marked that way, because they simplify.

::::{div}
:class: afondo
### 5 · Who proved `1 < 3`, and what ends up in the proof

```lean
import Mathlib

example (v : Vector ℕ 3) (i : ℕ) (h : i + 1 < 3) : ℕ := v[i]
example (v : Vector ℕ 3) (i : ℕ) : ℕ := v[i]

theorem div10 : 10 ∣ 1000 := by
  decide

#print div10
#print axioms div10

theorem nd : 10 ∣ 1000 := by
  native_decide

#print axioms nd
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"What ends up in the proof","etiqueta":"in depth · get_elem_tactic · of_decide_eq_true · native_decide","espera_error":true,"idea":"When you write `v[i]`, Lean calls an automatic tactic, `get_elem_tactic`, which tries to prove `i < 3` (it tries `omega`, among others). And `decide` leaves a tiny proof behind: “the calculation gives `true`”.","notas":{"1":"Above, in the messages: with `h : i + 1 < 3`, `v[i]` works without a word (`omega` gets `i < 3`); without a hypothesis, Lean can't prove `⊢ i < 3`. Now, `decide` proves 10 ∣ 1000.","2":"`#print div10` shows the proof: `of_decide_eq_true (id (Eq.refl true))`. `native_decide` does the same calculation, but compiled, outside the kernel, and pays for it with one more axiom."}},"archivo":"datos/trazas/23-automation-5.json"}
```

**Who proved `1 < 3`.** When you write `v[i]`, Lean needs a proof that *i* is a valid position, and it looks for it with a tactic, `get_elem_tactic`. Internally it tries several, among them `trivial`, `simp +arith` and `omega`. With `h : i + 1 < 3`, `omega` deduces `i < 3` and everything works silently. Without a hypothesis there's no way, and the error shows the goal that stayed open: `⊢ i < 3`. In `v[1]`, the goal was `1 < 3`, and one of those tactics closed it without us seeing it.

**What `decide` leaves behind.** `#print div10` answers `of_decide_eq_true (id (Eq.refl true))`. That's the whole proof: “the function that decides 10 ∣ 1000 returns `true`, and that's true by `rfl`”. The heavy part isn't in the proof but in checking it: the kernel has to **run** the calculation to see that it does indeed give `true`. That's why, when there are thousands of cases to check, `decide` is slow or gives up.

**`native_decide`.** It does the same calculation, but by compiling it to machine code and running it outside the kernel, much faster. The price shows up in `#print axioms nd`: besides `propext`, the proof depends on a new axiom, `nd._native.native_decide.ax_1_1` (the viewer shows it as `ax_1`; the numbers at the end depend on how Lean is run), which says “I trust what the compiler has calculated”. `#print axioms div10`, on the other hand, only shows `propext`. What those axioms are, and why it matters which ones appear, is the subject of the next chapter.
::::

:::{admonition} The same idea in three languages
:class: seealso
All three systems have a tactic for linear arithmetic, and all three stop at the same place: products of variables (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean: omega
example (x y : ℕ) (h : x + y ≤ 10) : x ≤ 10 := by omega
example (x y : ℕ) (h : x ≤ y) : x * x ≤ y * y := by omega
-- error: omega could not prove the goal
```

```coq
(* Rocq (Coq): lia *)
Require Import Lia.
Lemma l1 (x y : nat) : x + y <= 10 -> x <= 10.
Proof. lia. Qed.
Lemma l3 (x y : nat) : x <= y -> x * x <= y * y.
Proof. lia. Qed.
(* Error: Tactic failure:  Cannot find witness. *)
```

```isabelle
(* Isabelle: arith *)
lemma l1: "(x::nat) + y \<le> 10 \<Longrightarrow> x \<le> 10" by arith
lemma l3: "(x::nat) \<le> y \<Longrightarrow> x * x \<le> y * y" by arith
(* Failed to apply initial proof method *)
```

`omega`, `lia` (for *linear integer arithmetic*) and `arith` solve the same kind of problems: comparisons between sums of variables multiplied by numbers. And they fail in the same place, because arithmetic with products of variables is no longer decidable in general. It's a mathematical limit, not a flaw in any of the three.
:::

## Connections

- `decide` has been closing goals since Chapter 1; here you see that what it does is run a function that returns `true` or `false`. Chapter 7 already talked about decidable propositions.
- `omega` has been closing goals since Chapter 4; its territory is Presburger arithmetic.
- `simp` from Chapter 5 and `simp?` from Chapter 20: `@[simp]` rules applied from left to right.
- `get_elem_tactic` answers the question Chapter 22 left open.
- When `omega` gives up on products, `nlinarith` and `positivity` step in (Chapter 13).

## What is still missing

`#print axioms` showed `propext` in a proof made with nothing but `decide`, and a strange axiom in the `native_decide` one. `sorryAx` appeared in Chapter 3 and `Classical.choice` in Chapter 7. What is an axiom to Lean? Who really checks the proofs: the tactics, or something smaller and more reliable? And why does it matter which axioms appear? That's the subject of **The kernel and the axioms**.

## Exercises

1. **Divisibility.** Prove `7 ∣ 91` with `decide`.

2. **Remainders of squares.** Prove with `decide` that, for every *n* < 20, *n*² doesn't have remainder 2 when divided by 4.

3. **An equation.** Prove with `omega` that, if 3*x* + 1 = 10 (with *x* natural), then *x* = 3.

4. **Chained remainders.** Prove with `omega` that, if *n* has remainder 5 when divided by 6, it has remainder 2 when divided by 3.

5. **What `simp` uses.** Use `simp?` on `(l ++ []).length = l.length`, with `l : List ℕ`. Which rule does it suggest?

6. **Helping `omega`.** `omega` doesn't prove `y = 3` from `h : x * y = 6` and `hx : x = 2`. Why? Fix it with a tactic before `omega`.

::::{div}
:class: afondo
7. **The axioms of a calculation.** Prove `10 ∣ 1000` with `decide` and with `native_decide`, and compare what `#print axioms` answers in each case.

8. **A rule for `triple`.** Define `triple (n : ℕ) : ℕ := 3 * n`, give it an `@[simp]` rule and prove `triple 2 = 6` with `simp`.
::::

## Answers

1. `example : 7 ∣ 91 := by decide`. 91 = 7 · 13.
2. `example : ∀ n < 20, n ^ 2 % 4 ≠ 2 := by decide`. There are twenty cases, and the remainder isn't 2 in any of them (squares only have remainder 0 or 1 when divided by 4).
3. `example (x : ℕ) (h : 3 * x + 1 = 10) : x = 3 := by omega`.
4. `example (n : ℕ) (h : n % 6 = 5) : n % 3 = 2 := by omega`.
5. `simp only [List.append_nil]`: adding the empty list at the end doesn't change anything.
6. `omega` treats `x * y` as just another unknown and doesn't replace *x* with 2. With `subst hx`, the hypothesis becomes `2 * y = 6`, which is linear:
   ```lean
   example (x y : ℕ) (h : x * y = 6) (hx : x = 2) : y = 3 := by
     subst hx
     omega
   ```

::::{div}
:class: afondo
7. With `decide`: `[propext]`. With `native_decide`: `[propext, nd._native.native_decide.ax_1_1]` (the name of the axiom includes the name of the theorem). The extra axiom means “I trust the result of the compiled code”.
8. The three lines:
   ```lean
   def triple (n : ℕ) : ℕ := 3 * n
   @[simp] theorem triple_eq (n : ℕ) : triple n = 3 * n := rfl
   example : triple 2 = 6 := by simp
   ```
   The rule is proved with `rfl` because it's exactly the definition.
::::
