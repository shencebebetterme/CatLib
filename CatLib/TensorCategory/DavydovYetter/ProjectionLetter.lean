/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:06:22 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.RightProjection
public import CatLib.TensorCategory.DavydovYetter.ThroughPrepend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The relative projection on one coend letter
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (A V : RelativeCenter F)
local notation "G" => comonad p
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))

omit [LeftRigidCategory C] [RightRigidCategory D] in
theorem tensor_cross (X : C) :
    ((A ⊗ V : RelativeCenter F).2.β X).hom =
      (cross V A.1 X).hom ≫ (A.2.β X).hom ▷ V.1 ≫ (α_ _ _ _).hom := by
  change (RelativeHalfBraiding.crossProduct (A.2.β X) (V.2.β X)).hom = _
  simp only [RelativeHalfBraiding.crossProduct, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, cross_hom, assoc]

/-- On the universal coend family, the component of the projection
acts by the half-braiding of the appended factor. -/
theorem part_rightMap (X : C) :
    (p (A.1 ⊗ V.1)).part.app X ≫ F.obj X ◁ (rightMap p A V).f =
      (cross V A.1 X).hom ≫ (p A.1).part.app X ▷ V.1 ≫ (α_ _ _ _).hom := by
  rw [← p.unit_crossing, assoc]
  change p.unit (A.1 ⊗ V.1) ▷ F.obj X ≫ (((G).obj (A ⊗ V)).2.β X).hom ≫ _ = _
  erw [← (rightMap p A V).comm X, ← assoc, ← comp_whiskerRight, unit_rightMap,
    tensor_cross, ← p.unit_crossing A.1 X, comp_whiskerRight (p.unit A.1 ▷ F.obj X)]
  erw [← assoc, ← cross_natural V (p.unit A.1)]
  rw [assoc, assoc]
  rfl

end CatLib.DavydovYetter.Bar
