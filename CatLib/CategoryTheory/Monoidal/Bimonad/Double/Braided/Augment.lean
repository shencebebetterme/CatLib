/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:57:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Section
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Representation

/-! # A compatible augmentation of the centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Centralizer Bimonad
variable {T : Monad C} [BraidedCategory C]
variable [IsBimonad T] [RightRigidCategory C] (P : Centralizer T.toFunctor)
local notation "H" => Universal.obj (P (𝟙_ C))

def aug : Augmentation P.oplaxMonad where
  e := {
    app X := (P X).desc (trivialPass T X)
    naturality X Y f := by
      apply (P X).hom_ext
      intro A
      erw [whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc f,Universal.fac,Universal.fac_assoc]
      exact trivial_natural f A }
  unit X := (P.unit_desc _).trans (trivial_close X)
  mul X := P.desc_binary _ _ (trivial_binary X)
  tensor X Y := by
    apply (P (X ⊗ Y)).hom_ext
    intro A
    have h (M : C) : (P M).part.post ((P M).desc (trivialPass T M)) = trivialPass T M :=
      ((P M).equiv _).apply_symm_apply _
    dsimp only
    erw [whiskerLeft_comp,P.delta_post,h,h,trivial_stack,Universal.fac]
  one := by
    dsimp only
    rw [trivial_empty]
    rfl

theorem aug_post (X : C) :
    (P X).part.post ((aug P).e.app X) = trivialPass T X :=
  ((P X).equiv _).apply_symm_apply _

abbrev atUnit : Universal (𝟭 C) T.toFunctor :=
  (P (𝟙_ C)).pre (leftUnitorNatIso C).symm

@[reassoc]
theorem aug_u (X A : C) :
    (P X).part.app A ≫ T.obj A ◁ ((aug P).u X).f =
      (β_ A X).inv ≫ (atUnit P).part.app A ▷ X ≫ (α_ _ _ _).hom := by
  change _ ≫ T.obj A ◁ (P.map (λ_ X).inv ≫ P.delta (𝟙_ C) X ≫ H ◁ (aug P).e.app X) = _
  rw [← id_tensorHom H,whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,P.delta_post,
    P.post_id,aug_post,stack_horizontal]
  have h : (𝟙_ C) ◁ T.η.app A ≫ ((P (𝟙_ C)).part.app (T.obj A) ≫ T.μ.app A ▷ H) =
      (P (𝟙_ C)).part.app A := by
    erw [P.part_nat_assoc,← comp_whiskerRight,T.right_unit]
    simp
  change _ ≫ horizontal _ ((β_ A X).inv ≫ T.η.app A ▷ X) = (β_ A X).inv ≫
    ((λ_ A).inv ≫ (P (𝟙_ C)).part.app A) ▷ X ≫ _
  unfold horizontal
  rw [whiskerLeft_comp,assoc,associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,h]
  monoidal

@[reassoc]
theorem aug_v (X A : C) :
    (P X).part.app A ≫ T.obj A ◁ ((aug P).v X).f =
      X ◁ (atUnit P).part.app A ≫ (α_ X (T.obj A) H).inv ≫
      (β_ (T.obj A) X).inv ▷ H ≫ (α_ _ _ _).hom := by
  change _ ≫ T.obj A ◁ (P.map (ρ_ X).inv ≫ P.delta X (𝟙_ C) ≫ (aug P).e.app X ▷ H) = _
  erw [← tensorHom_id _ H,whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,P.delta_post,
    P.post_id,aug_post,stack_horizontal,trivial_lift]
  change _ ≫ horizontal _ _ = X ◁ ((λ_ A).inv ≫ (P (𝟙_ C)).part.app A) ≫ _
  unfold horizontal
  monoidal

theorem compatible : (aug P).Compatible := by
  rw [Augmentation.compatible_iff]
  intro X
  apply (P X).hom_ext
  intro A
  rw [whiskerLeft_comp,aug_v,aug_u_assoc]
  erw [← braiding_inv_naturality_right_assoc,
    braiding_tensor_left_inv]
  simp only [assoc,Iso.inv_hom_id_assoc]
  erw [← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,comp_id]
  rfl

end Braided
end CatLib.HopfDouble
