/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.SimpleUnit.Laws
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

@[expose] public section
open CatLib
/-! # The pairing of the morphisms out of the unit object given by a duality -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Retraction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- A non-zero morphism from a simple object to a direct sum of finitely many simple objects
has a retraction. -/
theorem _root_.CatLib.HasSimpleBiproduct.exists_comp_eq_id {S Y : C} [Simple S]
    (hY : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    {φ : S ⟶ Y} (hφ : φ ≠ 0) : ∃ r : Y ⟶ S, φ ≫ r = 𝟙 S := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hY
  have h : ∃ i, φ ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hφ
    have h0 : φ ≫ e.hom = 0 := hb.isLimit.hom_ext fun ⟨j⟩ => by simpa using h j
    rw [← cancel_mono e.hom, h0, zero_comp]
  obtain ⟨i, hi⟩ := h
  have := hT i
  have := isIso_of_hom_simple hi
  exact ⟨e.hom ≫ b.π i ≫ inv (φ ≫ e.hom ≫ b.π i), by
    rw [← Category.assoc, ← Category.assoc, Category.assoc φ, IsIso.hom_inv_id]⟩

end Retraction

end CatLib.TensorCategory
