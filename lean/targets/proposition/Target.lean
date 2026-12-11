import Mathlib

def wishpool_target_prop : Prop :=
  let feasible : ℕ → Prop := fun t =>
    ∃ (f : ℤ → ℕ) (c : ℤ → Fin 7),
      (∀ x, 1 ≤ f x ∧ f x ≤ t) ∧
      (∀ u v, u ≠ v → f u = f v → (f u : ℤ) < |u - v|) ∧
      (∀ x (i : Fin 7), ∃ a, c a = i ∧ |x - a| ≤ (f a : ℤ))
  feasible 6 ∧ ∀ t : ℕ, feasible t → 6 ≤ t
