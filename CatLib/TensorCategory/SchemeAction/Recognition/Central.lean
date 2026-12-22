/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:03:52 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Criterion
public import CatLib.TensorCategory.RelativeModular.Perfect
public import CatLib.TensorCategory.ExactSequence.Central.NormalExact

/-! # Removing exactness from the finite equivariantization criterion -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory Limits MonoidalCategory Bimonad
open scoped Bimonad
open Recognition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D]

variable {F : C ⥤ D} [F.Additive] [F.Monoidal] [IsTensorFunctor k F]
  {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)


open RelativeCenter

include b in
theorem byModules_iff_central (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    ByModules k F ↔ Central k b := by
  let := TensorFunctor.limits k (F := F)
  let := FiniteLeftAdjoint.isRightAdjoint k F
  let l := Adjunction.ofIsRightAdjoint F
  let := (DominantBySubobjects.iff_right k b).mp d
  have p := (RelativeModular.right_exact_iff k b).mp (TensorFunctor.exact_of_normal k b n)
  have h := (RelativeModular.left_exact_iff k l).mpr p
  rw [byModules_iff_regular k l b n d,central_perfect k l b n d,and_iff_left h]

/-- No adjunctions or exactness tests are needed in the statement. -/
theorem byModules_iff_push (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    ByModules k F ↔ IsNormalTensorFunctor (push F) := by
  let := TensorFunctor.limits k (F := F)
  let := TensorFunctor.colimits k (F := F)
  let := FiniteLeftAdjoint.isRightAdjoint k F
  let := FiniteRightAdjoint.isLeftAdjoint k F
  let l := Adjunction.ofIsRightAdjoint F
  let r := Adjunction.ofIsLeftAdjoint F
  rw [byModules_iff_central k r n d,RelativeCenter.central_iff k l r n]

end CatLib.SchemeAction