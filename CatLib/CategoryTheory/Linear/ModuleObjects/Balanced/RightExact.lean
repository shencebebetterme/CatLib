/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:17:08 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Quotients
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers


/-! # Balanced tensor products preserve finite colimits in each variable
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

variable (X : ModuleObjects k K C) {J : Type*} [Category* J] [HasColimitsOfShape J C]

/-- All shapes preserved by the ordinary tensor product pass to the quotient. -/
theorem preservesLeft [PreservesColimitsOfShape J (tensorLeft X.obj)] :
    PreservesColimitsOfShape J (tensorLeft X) :=
  ⟨fun {H} => left_preserves X H⟩

theorem preservesRight [PreservesColimitsOfShape J (tensorRight X.obj)] :
    PreservesColimitsOfShape J (tensorRight X) :=
  ⟨fun {H} => right_preserves X H⟩

variable (C) in
omit [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ A : C, PreservesFiniteColimits (tensorLeft A)]
    [∀ A : C, PreservesFiniteColimits (tensorRight A)] in
theorem finiteColimits : HasFiniteColimits C := by
  have : HasCoequalizers C := Preadditive.hasCoequalizers_of_hasCokernels
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

scoped instance tensorLeft_rightExact : PreservesFiniteColimits (tensorLeft X) where
  preservesFiniteColimits J _ _ := by
    have := finiteColimits C
    exact preservesLeft X

scoped instance tensorRight_rightExact : PreservesFiniteColimits (tensorRight X) where
  preservesFiniteColimits J _ _ := by
    have := finiteColimits C
    exact preservesRight X

end CatLib.ModuleObjects.Balanced
