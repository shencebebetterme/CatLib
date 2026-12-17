/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:01:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.FusionCategory.Center.NondegeneratePairs

/-! # The two module endofunctors supplied by a braiding

For H⁺ the action of X crosses Y by c(X,Y). For H⁻ it crosses by
c(Y,X)⁻¹. The negative functor has the reverse tensor product on its
source. Both monoidal structures come from the central action.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
local notation "D" => DualModuleCategory C M k

/-- The positive functor of (8.21), with the original tensor product on C. -/
def positiveInduction : C ⥤ D :=
  Center.ofBraided C ⋙ centerAction (C := C) (M := M) (k := k) ⋙ Center.forget D

instance : (positiveInduction k C M).Monoidal := by unfold positiveInduction; infer_instance

/-- The negative functor of (8.21), with reversed tensor product on C. -/
def negativeInduction : Cᴹᵒᵖ ⥤ D :=
  unmopFunctor C ⋙ FusionCenter.reverseBraided (A := C) ⋙
    centerAction (C := C) (M := M) (k := k) ⋙ Center.forget D

instance : (negativeInduction k C M).Monoidal := by
  unfold negativeInduction
  infer_instance

/-- The positive module constraint in EGNO's direction. Mathlib's lax
left-linear constraint points the other way, so its isomorphism is inverted. -/
theorem positiveInduction_constraint (X Y : C) (m : M) :
    (Functor.LeftLinear.μₗIso (((positiveInduction k C M).obj X).unmop.obj.toFunctor) Y m).inv =
      (αₗ X Y m).inv ≫ (β_ X Y).hom ⊵ₗ m ≫ (αₗ Y X m).hom := by
  change (centralActionIso ((Center.ofBraided C).obj X) Y m).hom = _
  rfl

/-- The negative module constraint uses the inverse braiding in the opposite order. -/
theorem negativeInduction_constraint (X Y : C) (m : M) :
    (Functor.LeftLinear.μₗIso (((negativeInduction k C M).obj (mop X)).unmop.obj.toFunctor) Y m).inv =
      (αₗ X Y m).inv ≫ (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom := by
  change (centralActionIso ((FusionCenter.reverseBraided (A := C)).obj X) Y m).hom = _
  rfl

end CatLib.DualModuleCategory
