/- Mini.lean · lo justo de Mathlib para pasar por Lean, sin Mathlib, los programas del libro que solo usan el Lean de base:
   las letras ℕ y ℤ, como las define Mathlib, y Even. Lo usa lean.py. -/
import Lean
notation "ℕ" => Nat
notation "ℤ" => Int
def Even {α : Type u} [Add α] (a : α) : Prop := ∃ r, a = r + r
