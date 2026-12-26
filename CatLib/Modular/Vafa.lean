/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Ribbon
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
open CatLib
/-! # The Anderson–Moore–Vafa equation in a braided fusion category with a twist -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Decomposition

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A direct sum of finitely many simple objects is a finite direct sum of chosen
representatives of classes of simple objects: there are inclusions `ι j` and projections `π j`
of summands `(s j).rep` with `ι j ≫ π j = 𝟙`, `ι j ≫ π j' = 0` for `j ≠ j'` and
`∑ j, π j ≫ ι j = 𝟙`. -/
theorem _root_.CatLib.HasSimpleBiproduct.exists_decomposition_out {A : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (A ≅ b.pt)) :
    ∃ (n : ℕ) (s : Fin n → SimpleClass C) (ι : ∀ j, (s j).rep ⟶ A) (π : ∀ j, A ⟶ (s j).rep),
      (∀ j, ι j ≫ π j = 𝟙 (s j).rep) ∧ (∀ j j', j ≠ j' → ι j ≫ π j' = 0) ∧
        ∑ j, π j ≫ ι j = 𝟙 A := by
  classical
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have u : ∀ j, (@SimpleClass.of C _ _ (S j) (hS j)).rep ≅ S j := fun j =>
    (@SimpleClass.rep_iso C _ _ (S j) (hS j)).some
  refine ⟨n, fun j => @SimpleClass.of C _ _ (S j) (hS j), fun j => (u j).hom ≫ b.ι j ≫ e.inv,
    fun j => e.hom ≫ b.π j ≫ (u j).inv, ?_, ?_, ?_⟩
  · intro j
    have h1 : b.ι j ≫ b.π j = 𝟙 (S j) := by simp [b.ι_π j j]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h1, Iso.hom_inv_id]
  · intro j j' hjj'
    have h1 : b.ι j ≫ b.π j' = 0 := by simp [b.ι_π j j', hjj']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h1, zero_comp, comp_zero]
  · have h1 : ∀ j, (e.hom ≫ b.π j ≫ (u j).inv) ≫ (u j).hom ≫ b.ι j ≫ e.inv
        = e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv := fun j => by simp
    simp_rw [h1]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
      Iso.hom_inv_id]

end Decomposition

end CatLib.TensorCategory
