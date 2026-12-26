/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Fusion
public import CatLib.TensorCategory.SemisimpleDirectSum
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

@[expose] public section
open CatLib
/-! # Multiplicities of simple objects in a fusion category -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A direct sum of finitely many simple objects, given by a bilimit bicone, is isomorphic to
a chosen biproduct `⨁ S` of finitely many simple objects. -/
theorem _root_.CatLib.HasSimpleBiproduct.exists_iso_biproduct {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (_ : HasBiproduct S) (_ : ∀ i, Simple (S i)),
      Nonempty (X ≅ ⨁ S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have : HasBiproduct S := HasBiproduct.mk ⟨b, hb⟩
  exact ⟨n, S, this, hS, ⟨e ≪≫ (biproduct.uniqueUpToIso S hb)⟩⟩

end

section LocallyFinite

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

include k in
/-- In a locally finite semisimple linear category over an algebraically closed field, an
object with one-dimensional endomorphism space is simple. -/
theorem simple_of_finrank_end_eq_one (X : C) (h : finrank k (X ⟶ X) = 1) : Simple X := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := HasSimpleBiproduct.exists_iso_biproduct (CatLib.HasSimpleBiproducts.decompose X)
  exact Semisimple.simple_of_finrank_end_eq_one (k := k) e h

end LocallyFinite

section Tensor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

variable [AdmitsMultitensor k C] [HasSimpleBiproducts C]

include k in
/-- In a semisimple multitensor category, if `(Y, Y')` is an exact pairing and `Y` is simple,
then `Y'` is simple: the dual of a simple object is simple. -/
theorem simple_of_exactPairing_left (Y Y' : C) [Simple Y] [ExactPairing Y Y'] : Simple Y' := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := HasSimpleBiproduct.exists_iso_biproduct (CatLib.HasSimpleBiproducts.decompose Y')
  exact Semisimple.simple_of_exactPairing_left k Y Y' e

/-- In a semisimple multitensor category, the unit occurs exactly once in `Y ⊗ Y'` for `Y`
simple and `(Y, Y')` an exact pairing. -/
theorem finrank_unit_hom_tensor_dual (Y Y' : C) [Simple Y] [ExactPairing Y Y'] :
    finrank k (𝟙_ C ⟶ Y ⊗ Y') = 1 := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  exact Semisimple.finrank_unit_hom_tensor_of_simple Y Y'

/-- Frobenius reciprocity in a semisimple multitensor category: for `X` simple and an exact
pairing `(Y', Y)`, `dim Hom(Z, X ⊗ Y) = dim Hom(X, Z ⊗ Y')`. -/
theorem finrank_hom_tensor_eq_finrank_hom_tensor_dual (X Y Y' Z : C) [Simple X]
    [ExactPairing Y' Y] : finrank k (Z ⟶ X ⊗ Y) = finrank k (X ⟶ Z ⊗ Y') := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := HasSimpleBiproduct.exists_iso_biproduct
    (CatLib.HasSimpleBiproducts.decompose (Z ⊗ Y'))
  exact Semisimple.finrank_hom_tensor_eq_finrank_hom_tensor_dual X Y Y' Z e

end Tensor

end CatLib.TensorCategory
