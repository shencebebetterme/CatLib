/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:27:45 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.WordCrossing
public import CatLib.TensorCategory.Center.RelativeRigidUnit
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The word crossing is conjugate to a single relative half-braiding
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
variable {n m : ℕ} {P P' R R' Q B W : D}
  [MonoidalCategory C] [F.Monoidal] (V : RelativeCenter F)

open RelativeHalfBraiding
open CategoryTheory.Functor.Monoidal

theorem more_cross {X : C} (i : F.obj X ≅ P) (b : V.1 ⊗ P ≅ P ⊗ V.1)
    (hi : V.1 ◁ i.hom ≫ b.hom = (V.2.β X).hom ≫ i.hom ▷ V.1) (Y : C) :
    V.1 ◁ i.hom ▷ F.obj Y ≫ (crossTests b (V.2.β Y)).hom =
      (crossTests (V.2.β X) (V.2.β Y)).hom ≫ i.hom ▷ F.obj Y ▷ V.1 := by
  simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (V.1 ◁ i.hom ≫ b.hom) ▷ F.obj Y ⊗≫
          P ◁ (V.2.β Y).hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (V.2.β X).hom ▷ F.obj Y ⊗≫
          (i.hom ▷ (V.1 ⊗ F.obj Y) ≫ P ◁ (V.2.β Y).hom) ⊗≫ 𝟙 _ := by
      rw [hi]
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem pass_image (w : Word C n) {X : C} (i : F.obj X ≅ P)
    (b : V.1 ⊗ P ≅ P ⊗ V.1)
    (hi : V.1 ◁ i.hom ≫ b.hom = (V.2.β X).hom ≫ i.hom ▷ V.1) :
    ∃ (Z : C) (j : F.obj Z ≅ product F n P w),
      V.1 ◁ j.hom ≫ (pass V b w).hom = (V.2.β Z).hom ≫ j.hom ▷ V.1 := by
  induction n generalizing P X with
  | zero => exact ⟨X, i, by rw [pass_zero]; exact hi⟩
  | succ n ih =>
    rw [pass_succ]
    refine ih w.2 ((μIso F X w.1).symm ≪≫ whiskerRightIso i (F.obj w.1)) _ ?_
    have h : V.1 ◁ (μIso F X w.1).hom ≫ (V.2.β (X ⊗ w.1)).hom =
        (crossTests (V.2.β X) (V.2.β w.1)).hom ≫ (μIso F X w.1).hom ▷ V.1 := by
      simpa only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, assoc] using V.2.monoidal X w.1
    apply (cancel_epi (V.1 ◁ (μIso F X w.1).hom)).mp
    rw [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeft_comp, ← assoc,
      ← assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_comp,
      ← assoc, h, assoc, ← comp_whiskerRight, Iso.hom_inv_id_assoc, more_cross V i b hi]

local notation "I" => 𝟙_ D

theorem wordCross_image (w : Word C n) :
    ∃ (Z : C) (j : F.obj Z ≅ product F n (I) w),
      V.1 ◁ j.hom ≫ (wordCross V w).hom = (V.2.β Z).hom ≫ j.hom ▷ V.1 :=
  pass_image V w (εIso F).symm _ V.2.unit.symm

end CatLib.DavydovYetter.Bar
