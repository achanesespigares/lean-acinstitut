---
title: "Functions: injective and surjective"
subtitle: When a function doesn't repeat, when it reaches everything, and when you can undo it
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## Starting point

In high school, functions are formulas with a graph: *f*(*x*) = 2*x* + 1 is a line and *f*(*x*) = *x*² is a parabola. And some of them are said to “have an inverse”: the line does (solve *y* = 2*x* + 1 for *x* and you get *x* = (*y* − 1)/2), but the parabola doesn't, because *x*² = 4 has two solutions.

Behind that are two questions that have nothing to do with graphs. Can two different values of *x* go to the same *y*? If they can't, the function is **injective**. Does the function reach every possible value of *y*? If it does, it's **surjective**. And if it does both, it's **bijective**: then, and only then, you can undo it.

## The question

How do you write “injective” and “surjective” in Lean? How do you prove them, and how do you prove that a function is *not* one of them? What happens when you compose functions?

## The idea

Both definitions are sentences with quantifiers, and you prove them with the tools from Part II:

| Property | Definition in Mathlib | In words | To prove it |
|---|---|---|---|
| `Function.Injective f` | ∀ *a*₁ *a*₂, *f a*₁ = *f a*₂ → *a*₁ = *a*₂ | if they give the same result, they were equal | `intro a b h` and solve |
| `Function.Surjective f` | ∀ *b*, ∃ *a*, *f a* = *b* | every *b* has something that reaches it | `intro y` and `use` the candidate |
| `Function.Bijective f` | injective ∧ surjective | both things | `constructor` |

:::{important} What changes is the domain and the codomain
The same formula can be injective or not depending on where it lives. *x*² isn't injective in ℤ (1 and −1 go to 1), but it is in ℕ. 2*n* is surjective in ℝ, but not in ℕ (nothing reaches 1). That's why in Lean you always write the type: `fun x : ℤ => x ^ 2`.
:::

## Building it

### 1 · Injective: if they give the same result, they were equal

```lean
import Mathlib

#print Function.Injective

example : Function.Injective (fun x : ℤ => 2 * x + 1) := by
  intro a b h
  simp only at h
  omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Solving backward","etiqueta":"Injective · intro · simp only","idea":"To see that *f* is injective, you take two values with the same image and prove that they were the same one. With 2*a* + 1 = 2*b* + 1, you only have to solve.","notas":{"1":"Two values *a* and *b*, and the hypothesis that they go to the same place. The goal: *a* = *b*.","2":"`h` has the function not yet applied; `simp only` applies it: `h : 2 * a + 1 = 2 * b + 1`.","3":"Subtracting 1 and dividing by 2: *a* = *b*."}},"archivo":"datos/trazas/17-injective-1.json"}
```

- `#print Function.Injective` shows the definition as is: `∀ ⦃a₁ a₂ : α⦄, f a₁ = f a₂ → a₁ = a₂`. A ∀ and a →, so `intro a b h`.
- After the `intro`, `h` says `(fun x => 2 * x + 1) a = (fun x => 2 * x + 1) b`: the function hasn't been applied yet. `simp only at h` does the substitution and leaves `2 * a + 1 = 2 * b + 1`.
- What's left is solving for *a*: what we'd do on the board to find the inverse, but backward.

### 2 · Not injective: a counterexample

:::{tip} Predict
To prove that *x*² is **not** injective in ℤ, which two numbers would you choose?
:::

```lean
import Mathlib

example : ¬ Function.Injective (fun x : ℤ => x ^ 2) := by
  intro h
  have h1 := @h 1 (-1) (by norm_num)
  norm_num at h1
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Two that go to the same place","etiqueta":"¬ Injective · counterexample","idea":"“Not injective” is a negation: you assume it is and reach a contradiction. A counterexample provides it: 1² = (−1)², so injectivity would force 1 = −1.","notas":{"1":"You assume that *x*² is injective. You have to reach `False`.","2":"You apply `h` to 1 and −1. First you have to give it the proof that they go to the same place…","3":"…1² = (−1)², which `norm_num` checks. You get `h1 : 1 = -1`.","4":"And 1 = −1 is false."}},"archivo":"datos/trazas/17-injective-2.json"}
```

- “It isn't injective” is `¬ Function.Injective …`, that is, “if it were injective, there would be a contradiction” (Chapter 8). That's why it starts with `intro h`.
- The values *a*₁ and *a*₂ in the definition go between ⦃ ⦄: they're implicit, so Lean infers them. To give them by hand you write `@h 1 (-1)`. The third argument is the proof that 1² = (−1)².
- With that, `h1 : 1 = -1`, and `norm_num` knows it's false.
- The same pattern works for any “not injective”: find two different values with the same image.

### 3 · Surjective: giving the candidate

```lean
import Mathlib

example : Function.Surjective (fun x : ℤ => x + 3) := by
  intro y
  use y - 3
  ring

example : ¬ Function.Surjective (fun n : ℕ => 2 * n) := by
  intro h
  obtain ⟨n, hn⟩ := h 1
  simp only at hn
  omega
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"What reaches y?","etiqueta":"Surjective · use · obtain","idea":"Surjective is “for every *y*, there exists an *x* with *f x* = *y*”: you take *y* and give the *x*. To see that it isn't, one *y* that nothing reaches is enough.","notas":{"1":"An arbitrary *y*. You have to find what goes to it.","2":"The candidate comes from solving *x* + 3 = *y*: *x* = *y* − 3.","3":"(*y* − 3) + 3 = *y*.","4":"If 2*n* were surjective in ℕ, something would reach 1.","5":"That something is *n*, with `hn`.","6":"`hn : 2 * n = 1`.","7":"An even number can't be 1."}},"archivo":"datos/trazas/17-injective-3.json"}
```

- Surjective is a ∀ followed by a ∃: `intro y` and then `use` with the candidate (Chapter 9).
- You find the candidate the same way as on the board: solving *f*(*x*) = *y* for *x*. Lean doesn't look for it; it's up to you to give it.
- To see that 2*n* isn't surjective in ℕ, you choose a value it doesn't reach, 1, and take the ∃ apart with `obtain`. `2 * n = 1` is impossible in the natural numbers, and `omega` knows it.

### 4 · Composing functions

If *f* goes from α to β and *g* from β to γ, the composition *g* ∘ *f* goes from α to γ: first *f*, then *g*. Is injectivity preserved?

```lean
import Mathlib

example {α β γ : Type} (f : α → β) (g : β → γ) (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro a b h
  apply hf
  apply hg
  exact h
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The composition of injective functions is injective","etiqueta":"∘ · apply","idea":"From *g*(*f a*) = *g*(*f b*), the injectivity of *g* gives *f a* = *f b*, and the injectivity of *f* gives *a* = *b*. With `apply` you reason backward, from the goal.","notas":{"1":"`h : (g ∘ f) a = (g ∘ f) b`. The goal: *a* = *b*.","2":"Since *f* is injective, *f a* = *f b* is enough.","3":"Since *g* is injective, *g*(*f a*) = *g*(*f b*) is enough.","4":"And that's `h`: (*g* ∘ *f*) *a* is, by definition, *g*(*f a*)."}},"archivo":"datos/trazas/17-injective-4.json"}
```

- `{α β γ : Type}` says that the proof holds for any three types: you don't need to know what they are or what *f* and *g* do, only that they're injective.
- `apply hf` reasons backward: “to have *a* = *b*, *f a* = *f b* is enough”. It's using the injectivity of *f* as an implication (Chapter 6).
- At the end, `h` works as is because (*g* ∘ *f*) *a* is, by definition, *g*(*f a*): Lean sees it without any rewriting.
- In Mathlib it's `Function.Injective.comp`, with *g* first: `hg.comp hf`. There's a matching one for surjective functions, `Function.Surjective.comp`.

::::{div}
:class: afondo
### 5 · Bijective, and the inverse

A bijective function is injective and surjective at once. And that's precisely the condition for having an inverse: a function that undoes what the first one does.

```lean
import Mathlib

example : Function.Bijective (fun x : ℝ => 2 * x + 1) := by
  constructor
  · intro a b h
    simp only at h
    linarith
  · intro y
    use (y - 1) / 2
    ring

example : (fun y : ℝ => (y - 1) / 2) ∘ (fun x : ℝ => 2 * x + 1) = id := by
  funext x
  simp
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"There and back","etiqueta":"in depth · Bijective · funext","idea":"Bijective is injective ∧ surjective: `constructor` and each half as before. The inverse, *g*(*y*) = (*y* − 1)/2, composed with *f* gives the identity, and two functions are equal if they agree at every point.","notas":{"1":"Two goals: injective and surjective.","2":"Injective: two values with the same image…","3":"…`h : 2 * a + 1 = 2 * b + 1`…","4":"…and solving, *a* = *b*. In the reals, with `linarith`.","5":"Surjective: an arbitrary *y*.","6":"The candidate is the inverse: *x* = (*y* − 1)/2.","7":"2 · (*y* − 1)/2 + 1 = *y*.","8":"Two functions are equal if they give the same result at every *x*: `funext x`.","9":"(2*x* + 1 − 1)/2 = *x*: `simp` does the algebra."}},"archivo":"datos/trazas/17-injective-5.json"}
```

`Function.Bijective f` is, by definition, `Injective f ∧ Surjective f`. `constructor` splits it in two, and you prove each half as in sections 1 and 3.

The candidate for surjectivity, (*y* − 1)/2, is the inverse function. To check that it undoes *f* you prove that *g* ∘ *f* = id, an equality between functions. Two functions are equal if they give the same result at every point: it's the extensionality of Chapter 16, now for functions, and the tactic is called `funext`. After `funext x`, the goal is (*g* ∘ *f*) *x* = id *x*, and `simp` does the algebra.

In Mathlib, the relation between being bijective and having an inverse is a theorem: `Function.bijective_iff_has_inverse` says that *f* is bijective if and only if there exists *g* with `LeftInverse g f` (*g*(*f x*) = *x* for every *x*) and `RightInverse g f` (*f*(*g y*) = *y* for every *y*).
::::

:::{admonition} The same idea in three languages
:class: seealso
*f*(*x*) = 2*x* + 1 is injective in the integers (checked with Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
example : Function.Injective (fun x : ℤ => 2 * x + 1) := by
  intro a b h
  simp only at h
  omega
```

```coq
(* Rocq (Coq) *)
Require Import ZArith Lia FinFun.
Open Scope Z_scope.
Lemma inj : Injective (fun x : Z => 2 * x + 1).
Proof.
  intros a b h.
  lia.
Qed.
```

```isabelle
(* Isabelle *)
lemma inj_double: "inj (\<lambda>x::int. 2 * x + 1)"
  apply (rule injI)
  apply simp
  done
```

The definition is the same in all three: if the images match, so do the values. In Rocq, `Injective` comes from the library `FinFun`, and `intros` already applies the function, so `lia` (Rocq's `omega`) can solve it right away. In Isabelle it's called `inj`; the rule `injI` takes the two values and the hypothesis, and `simp` solves it. In the file, the λ of the function is written `\<lambda>`.
:::

## Connections

- Injective is a ∀ with a → (Chapters 6 and 9); surjective is a ∀ with a ∃ (Chapter 9); “not injective” and “not surjective” are negations (Chapter 8).
- `funext` is the extensionality of Chapter 16 for functions.
- The inverse of a bijective function is what Chapter 27 uses: decrypting in RSA is the inverse of encrypting, and proving it means proving that their composition is the identity.
- Chapter 18 works with functions from ℕ to ℝ: sequences.

## What is still missing

A function from ℕ to ℝ is an infinite list of numbers: *a*₀, *a*₁, *a*₂… A sequence. What does it mean for it to get close to a number? On the board you say it “tends to” the number, and you draw little dots crowding up against a line. But to prove it you need ε, *N* and three quantifiers in a row. We'll see it in **Sequences and limits**.

## Exercises

1. **Adding 5.** Prove that `fun n : ℕ => n + 5` is injective.

2. **Subtracting 1.** Prove that `fun x : ℤ => x - 1` is surjective. What candidate do you give?

3. **Half.** Prove that `fun n : ℕ => n / 2` isn't injective. Which two values go to the same place?

4. **The next one.** Prove that `fun n : ℕ => n + 1` isn't surjective. Which number doesn't it reach?

5. **With reals.** Prove that `fun x : ℝ => 3 * x - 2` is injective.

6. **Composing surjective functions.** Prove that if *f* and *g* are surjective, so is *g* ∘ *f*. Hint: `intro z`, two `obtain`s and `use x`.

::::{div}
:class: afondo
7. **The other way around.** Prove that if *g* ∘ *f* is injective, then *f* is injective. Does *g* have to be injective?

8. **On one line.** Prove Exercise 6 on one line with Mathlib's theorem for compositions of surjective functions.
::::

## Answers

1. `intro a b h`, `simp only at h`, `omega`.
2. ```lean
   example : Function.Surjective (fun x : ℤ => x - 1) := by
     intro y
     use y + 1
     ring
   ```
3. 0 and 1: both go to 0 (division of natural numbers rounds down).
   ```lean
   example : ¬ Function.Injective (fun n : ℕ => n / 2) := by
     intro h
     have h1 := @h 0 1 (by norm_num)
     norm_num at h1
   ```
4. It doesn't reach 0:
   ```lean
   example : ¬ Function.Surjective (fun n : ℕ => n + 1) := by
     intro h
     obtain ⟨n, hn⟩ := h 0
     simp only at hn
     omega
   ```
5. `intro a b h`, `simp only at h`, `linarith`.
6. ```lean
   example {α β γ : Type} (f : α → β) (g : β → γ) (hf : Function.Surjective f)
       (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
     intro z
     obtain ⟨y, hy⟩ := hg z
     obtain ⟨x, hx⟩ := hf y
     use x
     rw [Function.comp_apply, hx, hy]
   ```

::::{div}
:class: afondo
7. ```lean
   example {α β γ : Type} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) :
       Function.Injective f := by
     intro a b hab
     apply h
     simp only [Function.comp_apply, hab]
   ```
   *g* doesn't have to be injective: if *f a* = *f b*, then *g*(*f a*) = *g*(*f b*) for any *g*.
8. `hg.comp hf` (that is, `Function.Surjective.comp hg hf`).
::::
