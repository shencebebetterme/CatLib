/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:20:57 +08:00
-/
module

public import CatLib.TensorCategory.Center.MoritaProduct
public import CatLib.TensorCategory.Module.RegularDual

/-! # The regular Morita representative and the identity class -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaModule
open CategoryTheory MonoidalCategory MonoidalRightAction
open MoritaClasses
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem right_ext {D M : Type*} [Category* D] [Category* M] [MonoidalCategory D]
    (r s : MonoidalRightAction D M)
    (ho : r.actionObj = s.actionObj)
    (hr : HEq (@r.actionHomRight) (@s.actionHomRight))
    (hl : HEq (@r.actionHomLeft) (@s.actionHomLeft))
    (ha : HEq r.actionAssocIso s.actionAssocIso)
    (hu : HEq r.actionUnitIso s.actionUnitIso) : r = s := by
  have a := @r.actionHom_def
  have b := @s.actionHom_def
  obtain @⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_⟩ := r
  obtain @⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_⟩ := s
  cases ho
  cases hr
  cases hl
  cases ha
  cases hu
  congr 2
  funext _ _ _ _ f g
  exact (a f g).trans (b f g).symm

theorem bimodule_ext {C D M : Type*} [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
    {r s : MonoidalRightAction D M}
    (b : letI := r; BimoduleCategory C D M) (d : letI := s; BimoduleCategory C D M)
    (h : r = s) (ht : HEq b.translation d.translation) : HEq b d := by
  cases h
  cases b
  cases d
  cases ht
  rfl

section
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteTensorCategory k C]
attribute [local instance] regularLinearModuleCategory
local notation "R" => regularMoritaDualEquivalence k C

theorem regularDual_right : (R).rightAction = selfRightAction (C := C) := by
  refine right_ext (M := C) _ _ rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext m x y
    apply Iso.ext
    change ((α_ m x y).inv ≫ 𝟙 _) ≫ 𝟙 _ = (α_ m x y).inv
    simp
  · funext m
    apply Iso.ext
    change ((ρ_ m).hom ≫ 𝟙 _) ≫ 𝟙 _ = (ρ_ m).hom
    simp

theorem regularDual_bimodule : HEq (R).bimoduleCategory (BimoduleCategory.regular (C := C)) :=
  bimodule_ext _ _ (regularDual_right k C) HEq.rfl

/-- The two presentations of the regular right action have identical
tensorators and interchange, so they can be substituted in any assertion. -/
theorem regularDual_iff (Q : ∀ [_r : MonoidalRightAction C C], [BimoduleCategory C C C] → Prop) :
    @Q (R).rightAction (R).bimoduleCategory ↔ @Q (selfRightAction C) (BimoduleCategory.regular (C := C)) := by
  exact iff_of_eq (by congr 1 <;> first | exact regularDual_right k C | exact regularDual_bimodule k C)

end

universe u v
variable (k : Type*) [Field k] (C : Type (max u v)) [Category.{v} C] [FiniteTensorCategory k C]

def regular : MoritaModule k C C where
  carrier := C
  linearAction := regularLinearModuleCategory k
  exactAction P _ X := projective_tensor_right P X
  dual := regularMoritaDualEquivalence k C

local notation "I" => regular k C

theorem regular_right : (I).right = selfRightAction (C := C) :=
  regularDual_right k C

theorem regular_bimodule : HEq (I).bimodule (BimoduleCategory.regular (C := C)) :=
  regularDual_bimodule k C

theorem regular_iff (Q : ∀ [_r : MonoidalRightAction C C], [BimoduleCategory C C C] → Prop) :
    @Q (I).right (I).bimodule ↔ @Q (selfRightAction C) (BimoduleCategory.regular (C := C)) :=
  regularDual_iff k C Q

theorem regular_product : Nonempty (BimoduleTensorProduct.{v,max u v} k C C C
    (I).carrier (I).carrier (I).carrier) := by
  apply (regular_iff k C (fun [_] [_] =>
    Nonempty (BimoduleTensorProduct.{v,max u v} k C C C C C C))).mpr
  exact ⟨BimoduleTensorProduct.regular C k⟩

@[simp] theorem regular_class [IsAlgClosed k] : ofModule k C (I) = 1 := by
  obtain ⟨T⟩ := regular_product k C
  exact mul_left_cancel ((mul_of_product (I) (I) (I) T).trans (mul_one _).symm)

end CatLib.MoritaModule
