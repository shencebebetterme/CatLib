/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:00:50 +08:00
-/
import CatLib.Modular.WZW.Verlinde

/-! # Products in the WZW character basis -/

open CatLib CatLib.WZW CatLib.LieTheory.Affine
open scoped Classical
noncomputable section
variable (t : DynkinType) (k : ℕ) (a b c : Weight t k)

example :
    t.verlinde k a b c = ∑ x, t.normalizedS k a x * t.normalizedS k b x *
      star (t.normalizedS k c x) / t.normalizedS k (Weight.vacuum t k) x :=
  t.verlinde_eq k a b c

example : t.verlinde k a (t.charge k a) (Weight.vacuum t k) = 1 := by
  rw [t.verlinde_unit, ite_eq_left rfl]

example (h : t.charge k a ≠ b) : t.verlinde k a b (Weight.vacuum t k) = 0 := by
  rw [t.verlinde_unit, ite_eq_right h]

example : t.verlinde k (Weight.vacuum t k) b b = 1 := by simp

example : ∑ x, t.verlinde k a b x * x.qdim = (a.qdim : ℂ) * b.qdim :=
  t.verlinde_qdim k a b

example (s : Finset (Fin t.rank → ℕ)) (m : (Fin t.rank → ℕ) → ℕ)
    (h : ∀ y, t.character k a.val y * t.character k b.val y =
      ∑ x ∈ s, (m x : ℂ) * t.character k x y) :
    ∃ z : ℤ, t.verlinde k a b c = (z : ℂ) :=
  t.kacWalton_integral k a b c s m h

#print axioms DynkinType.verlinde_eq
#print axioms DynkinType.verlinde_assoc
#print axioms DynkinType.verlinde_qdim
#print axioms DynkinType.charge_vacuum
#print axioms DynkinType.normalizedS_vacuum_real
#print axioms DynkinType.qdim_charge
#print axioms DynkinType.verlinde_unit
#print axioms DynkinType.verlinde_duality
#print axioms DynkinType.verlinde_real
#print axioms DynkinType.kacWalton
#print axioms DynkinType.kacWalton_integral
