/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:19:49 +08:00
-/
module

public import CatLib.TensorCategory.Recoupling.Pentagon

/-! # Extending the pentagon to all paths

A recoupling matrix is usually given only on admissible paths. After zero
extension the same identity holds on the entire set of intermediate labels.
-/

@[expose] public section

namespace CatLib.Recoupling

/-- The unrestricted pentagon for an `F`-symbol vanishing off the fusion paths of `fus`. -/
theorem SatisfiesPentagon.unrestricted {I k : Type*} [Fintype I] [CommSemiring k]
    {fus : I → I → I → ℕ} {F : FSymbol I k} (pent : SatisfiesPentagon fus F)
    (support : ∀ {a b c d p q}, F a b c d p q ≠ 0 →
      (fus a b p ≠ 0 ∧ fus p c d ≠ 0) ∧ (fus b c q ≠ 0 ∧ fus a q d ≠ 0))
    (a b c d e x p z t : I) :
    ∑ y, F a b c p x y * F a y d e p t * F b c d t y z =
      F x c d e p z * F a b z e x t := by
  by_cases h : fus a b x ≠ 0 ∧ fus x c p ≠ 0 ∧ fus p d e ≠ 0 ∧
      fus c d z ≠ 0 ∧ fus b z t ≠ 0 ∧ fus a t e ≠ 0
  · obtain ⟨hx,hp,he,hz,ht,ha⟩ := h
    exact (pent a b c d e x p z t hx hp he hz ht ha).symm
  have zero : F x c d e p z * F a b z e x t = 0 := by
    by_contra ne
    have u := support (left_ne_zero_of_mul ne)
    have v := support (right_ne_zero_of_mul ne)
    exact h ⟨v.1.1, u.1.1, u.1.2, u.2.1, v.2.1, v.2.2⟩
  rw [zero]
  apply Finset.sum_eq_zero
  intro y _
  by_contra ne
  have u := support (left_ne_zero_of_mul (left_ne_zero_of_mul ne))
  have v := support (right_ne_zero_of_mul (left_ne_zero_of_mul ne))
  have w := support (right_ne_zero_of_mul ne)
  exact h ⟨u.1.1, u.1.2, v.1.2, w.2.1, w.2.2, v.2.2⟩

end CatLib.Recoupling
