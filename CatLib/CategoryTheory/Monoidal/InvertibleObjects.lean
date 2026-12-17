/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:26 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Simple

/-! # Tensor-invertible objects and pointed categories -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Tensor invertibility of `X` means a single object `Y` is an inverse on both sides.
This formulation also applies before making any choices of duals. -/
def IsTensorInvertible (X : C) : Prop :=
  ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

/-- The tensor unit is its own inverse. -/
theorem isTensorInvertible_unit : IsTensorInvertible (𝟙_ C) :=
  ⟨𝟙_ C, ⟨λ_ _⟩, ⟨ρ_ _⟩⟩

/-- EGNO's evaluation and coevaluation isomorphisms for the exact pairing of `X` and `Y`
exhibit `Y` as an inverse of `X`. -/
theorem isTensorInvertible_of_pairing (X Y : C) [ExactPairing X Y]
    [IsIso (ExactPairing.evaluation X Y)] [IsIso (ExactPairing.coevaluation X Y)] :
    IsTensorInvertible X :=
  ⟨Y, ⟨(asIso (ExactPairing.coevaluation X Y)).symm⟩, ⟨asIso (ExactPairing.evaluation X Y)⟩⟩

/-- Contract the middle pair `Y ⊗ Y'` and then the outer pair `X ⊗ X'`.
The resulting isomorphism gives the inverse formula for products. -/
def contractTensorInverses {X X' Y Y' : C} (eX : X ⊗ X' ≅ 𝟙_ C)
    (eY : Y ⊗ Y' ≅ 𝟙_ C) : (X ⊗ Y) ⊗ (Y' ⊗ X') ≅ 𝟙_ C :=
  α_ _ _ _ ≪≫ whiskerLeftIso X ((α_ _ _ _).symm ≪≫ whiskerRightIso eY X' ≪≫ λ_ X') ≪≫ eX

/-- For inverse pairs `X, X'` and `Y, Y'`, the inverse of `X ⊗ Y` is `Y' ⊗ X'`. -/
theorem IsTensorInvertible.tensor {X Y : C} (hX : IsTensorInvertible X)
    (hY : IsTensorInvertible Y) : IsTensorInvertible (X ⊗ Y) := by
  obtain ⟨X', ⟨rX⟩, ⟨lX⟩⟩ := hX
  obtain ⟨Y', ⟨rY⟩, ⟨lY⟩⟩ := hY
  exact ⟨Y' ⊗ X', ⟨contractTensorInverses rX rY⟩, ⟨contractTensorInverses lY lX⟩⟩

/-- A categorical group is a monoidal groupoid whose objects are all tensor-invertible. -/
structure IsCategoricalGroup (C : Type*) [Category* C] [MonoidalCategory C] : Prop where
  groupoid : IsGroupoid C
  invertible : ∀ X : C, IsTensorInvertible X

/-- A tensor category is pointed when each simple object admits a tensor inverse. -/
def IsPointedTensorCategory [HasZeroMorphisms C] : Prop :=
  ∀ X : C, Simple X → IsTensorInvertible X

end CatLib
