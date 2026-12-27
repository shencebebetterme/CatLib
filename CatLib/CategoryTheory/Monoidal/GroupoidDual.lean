/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:05:22 +08:00
-/
module

public import CatLib.CategoryTheory.DualityFunctor.Properties
public import Mathlib.CategoryTheory.Groupoid

/-!
# Inversion in a right rigid monoidal groupoid

Inverting the arrows identifies a monoidal groupoid with its opposite.
Taking right duals after this operation gives a monoidal equivalence
to the category with the reversed tensor product. Essential surjectivity
uses only the two invertible evaluations.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Groupoid
open MonoidalCategory MonoidalOpposite Opposite
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Groupoid C] [MonoidalCategory C]

instance invEquivalence_monoidal : (invEquivalence C).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left f Z := by
      apply Quiver.Hom.unop_inj
      simp
      rfl
    μIso_hom_natural_right Z f := by
      apply Quiver.Hom.unop_inj
      simp
      rfl
    associativity X Y Z := by
      apply Quiver.Hom.unop_inj
      simp
      rfl
    left_unitality X := by
      apply Quiver.Hom.unop_inj
      simp
      rfl
    right_unitality X := by
      apply Quiver.Hom.unop_inj
      simp
      rfl }

variable [RightRigidCategory C]

theorem rightDual_essSurj : (rightDualOpFunctor C).EssSurj where
  mem_essImage Y := by
    let X := unmop Y
    let Z : C := (Xᘁ)ᘁ
    refine ⟨op (Xᘁ),⟨Iso.mop ?_⟩⟩
    exact (ρ_ Z).symm ≪≫ whiskerLeftIso Z (asIso (ε_ X (Xᘁ))).symm ≪≫
      (α_ Z (Xᘁ) X).symm ≪≫ whiskerRightIso (asIso (ε_ (Xᘁ) Z)) X ≪≫ λ_ X

/-- Invert both objects and arrows, reversing tensor order. -/
def dualEquivalence : C ≌ Cᴹᵒᵖ :=
  letI : (rightDualOpFunctor C).IsEquivalence := { essSurj := rightDual_essSurj C }
  (invEquivalence C).trans (rightDualOpFunctor C).asEquivalence

instance dualEquivalence_monoidal : (dualEquivalence C).functor.Monoidal :=
  inferInstanceAs ((invEquivalence C).functor ⋙ rightDualOpFunctor C).Monoidal

end CategoryTheory.Groupoid
