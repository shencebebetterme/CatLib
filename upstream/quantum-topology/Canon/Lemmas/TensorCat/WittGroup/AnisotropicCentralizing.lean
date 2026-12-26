/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Completely anisotropic categories that centralize each other in a Drinfeld centre.
-/
public import Canon.Lemmas.TensorCat.CentralAlgebra.Central
public import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
public import Canon.Lemmas.TensorCat.FPdimCatLowerBound
public import Canon.Lemmas.TensorCat.WittGroup.Products

@[expose] public section
/-! # Completely anisotropic categories that centralize each other in a Drinfeld centre -/

universe w v v' u u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]

include k in
/-- A central functor out of a category in which every connected étale algebra is the unit is
full. -/
theorem full_central_of_anisotropic (i : C ⥤ DrinfeldCenter A) [i.Braided] [i.Additive]
    [i.Linear k]
    (hC : ∀ (E : C) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C)) :
    (i ⋙ DrinfeldCenter.forget A).Full := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨E, _, hE, hdim⟩ := exists_condensable_of_central k i
  obtain ⟨u⟩ := hC E hE
  refine full_of_forall_hom_unit_eq_zero k _ fun X hX f hf => ?_
  have := fun X Y : A => IsLocallyFinite.finite_hom (k := k) X Y
  have h : 0 < Module.finrank k (X ⟶ 𝟙_ C) := by
    rw [← (Linear.homCongr k (Iso.refl X) u).finrank_eq, hdim]
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h
  have := IsLocallyFinite.hasKernels k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : IsIso g := isIso_of_hom_simple hg
  exact ⟨asIso g⟩

omit [IsAlgClosed k] [CharZero k] [BraidedCategory C] [IsFusion k C] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsFusion k A] in

variable {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]

end TensorCat
