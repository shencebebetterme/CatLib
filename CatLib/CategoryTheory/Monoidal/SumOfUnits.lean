/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:43:14 +08:00
-/
module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Finite biproducts of the tensor unit

The condition `X ≅ ⨁ fun _ : Fin n => 𝟙_ C` makes sense before imposing
braiding or semisimplicity. An additive monoidal functor preserves such
presentations, and a fully faithful one reflects them.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits

/-- A finite biproduct of tensor units, including `n = 0` for the zero object. -/
def IsSumOfTensorUnits {C : Type*} [Category* C] [MonoidalCategory C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] (X : C) : Prop :=
  ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C)

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal]

/-- The comparison `F.obj (⨁ fun _ : Fin n => 𝟙_ C) ≅ ⨁ fun _ : Fin n => 𝟙_ D`
uses the inverse unit isomorphism on each summand. -/
def mapSumOfTensorUnitsIso (n : ℕ) :
    F.obj (⨁ fun _ : Fin n => 𝟙_ C) ≅ ⨁ fun _ : Fin n => 𝟙_ D :=
  F.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => (Functor.Monoidal.εIso F).symm)

/-- Additive tensor functors preserve the condition `IsSumOfTensorUnits X`. -/
theorem IsSumOfTensorUnits.map {X : C} (h : IsSumOfTensorUnits X) :
    IsSumOfTensorUnits (F.obj X) := by
  obtain ⟨n, ⟨e⟩⟩ := h
  exact ⟨n, ⟨F.mapIso e ≪≫ mapSumOfTensorUnitsIso F n⟩⟩

/-- A tensor embedding detects finite sums of units by lifting the presentation
of `F.obj X` along the fully faithful functor `F`. -/
theorem isSumOfTensorUnits_map_iff (ff : F.FullyFaithful) (X : C) :
    IsSumOfTensorUnits (F.obj X) ↔ IsSumOfTensorUnits X := by
  refine ⟨?_, fun h => h.map F⟩
  rintro ⟨n, ⟨e⟩⟩
  exact ⟨n, ⟨ff.preimageIso (e ≪≫ (mapSumOfTensorUnitsIso F n).symm)⟩⟩

end CatLib
