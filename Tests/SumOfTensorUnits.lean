/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:44:49 +08:00
-/
import CatLib.CategoryTheory.Monoidal.SumOfUnits

/-! Preservation and reflection of sums of the unit in additive monoidal categories. -/

assert_not_exists CatLib.FusionCategory CatLib.centralizerClasses

open CategoryTheory MonoidalCategory Limits CatLib

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal]

-- Preservation only needs an additive monoidal functor.
example {X : C} (e : IsSumOfTensorUnits X) : IsSumOfTensorUnits (F.obj X) :=
  e.map F

-- A chosen presentation can be transported without losing the number of summands.
noncomputable example {X : C} {n : ℕ} (e : X ≅ ⨁ fun _ : Fin n => 𝟙_ C) :
    F.obj X ≅ ⨁ fun _ : Fin n => 𝟙_ D :=
  F.mapIso e ≪≫ mapSumOfTensorUnitsIso F n

-- A fully faithful functor also reflects the property.
example (ff : F.FullyFaithful) {X : C} (e : IsSumOfTensorUnits (F.obj X)) :
    IsSumOfTensorUnits X :=
  (isSumOfTensorUnits_map_iff F ff X).mp e

#print axioms CatLib.IsSumOfTensorUnits.map
#print axioms CatLib.isSumOfTensorUnits_map_iff
