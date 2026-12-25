/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:06:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Merge
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The four binary cofaces in the automorphism group

All maps are those of the same cosimplicial group used for arbitrary
degrees. Associators and tensorators need not be identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
open CategoryTheory.Functor.Monoidal CatLib.Cosimplicial
variable (F : C ⥤ D) [F.Monoidal] (s : Aut (two (ofMonoidal D) F))

theorem binary_face0 :
    (automorphisms F).δ 0 (twoAut F s) = threeAut F (face20 (ofMonoidal D) F s) := by
  apply aut_toEnd_injective
  apply binary_zero F s.toEnd (face20 (ofMonoidal D) F s).toEnd
  intro U V W
  change ((α_ (F.obj U) (F.obj V) (F.obj W)).hom ≫ (𝟙 (F.obj U) ⊗ₘ s.asIso.hom.app (V,W)) ≫ inv (α_ (F.obj U) (F.obj V) (F.obj W)).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, comp_id, id_tensorHom]
  rfl

theorem binary_face1 :
    (automorphisms F).δ 1 (twoAut F s) =
      threeAut F (face21 (comparison (inferInstance : F.Monoidal)) s) := by
  apply aut_toEnd_injective
  apply binary_one F s.toEnd (face21 (comparison (inferInstance : F.Monoidal)) s).toEnd
  intro U V W
  change (((μIso F U V).hom ⊗ₘ 𝟙 (F.obj W)) ≫ s.asIso.hom.app (U ⊗ V,W) ≫
    ((μIso F U V).inv ⊗ₘ 𝟙 (F.obj W))) ≫ _ = _
  erw [tensorHom_id, tensorHom_id, Category.assoc, Category.assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, comp_id]
  rfl

theorem binary_face2 :
    (automorphisms F).δ 2 (twoAut F s) =
      threeAut F (face22 (comparison (inferInstance : F.Monoidal)) s) := by
  apply aut_toEnd_injective
  apply binary_two F s.toEnd (face22 (comparison (inferInstance : F.Monoidal)) s).toEnd
  intro U V W
  change (((α_ (F.obj U) (F.obj V) (F.obj W)).hom ≫ (𝟙 (F.obj U) ⊗ₘ (μIso F V W).hom)) ≫ s.asIso.hom.app (U,V ⊗ W) ≫
    (𝟙 (F.obj U) ⊗ₘ (μIso F V W).inv) ≫ inv (α_ (F.obj U) (F.obj V) (F.obj W)).hom) ≫ _ = _
  erw [id_tensorHom, id_tensorHom]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, comp_id, Category.assoc]
  rfl

theorem binary_face3 :
    (automorphisms F).δ 3 (twoAut F s) = threeAut F (face23 (ofMonoidal D) F s) := by
  apply aut_toEnd_injective
  apply binary_three F s.toEnd (face23 (ofMonoidal D) F s).toEnd
  intro U V W
  exact tensorHom_id _ _

theorem cycle_two : Cycle (automorphisms F) (twoAut F s) ↔
    TwoCycle (comparison (inferInstance : F.Monoidal)) s := by
  erw [cycle_two_iff, binary_face0, binary_face2, binary_face3, binary_face1, ← map_mul,
    ← map_mul, (threeAut F).injective.eq_iff]
  rfl

end Low

end CatLib.TensorNerve
