/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:27:18 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Carry
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reassociate a left tensor factor and move it across an entire word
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

/-- Pull the first factor of the parameter out in front of the word. -/
def assocWord (F : C ⥤ D) (B : D) : {n : ℕ} → (P : D) → (w : Word C n) →
    product F n (B ⊗ P) w ≅ B ⊗ product F n P w
  | 0, _, _ => Iso.refl _
  | _+1, P, w =>
    asIso (onWord F (α_ B P (F.obj w.1)).hom w.2) ≪≫ assocWord F B (P ⊗ F.obj w.1) w.2

variable [MonoidalCategory C] [F.Monoidal] (V : RelativeCenter F)
open RelativeHalfBraiding

/-- Start with a specified crossing across the parameter. -/
def pass (b : V.1 ⊗ P ≅ P ⊗ V.1) (w : Word C n) :
    V.1 ⊗ product F n P w ≅ product F n P w ⊗ V.1 :=
  (assocWord F V.1 P w).symm ≪≫ asIso (onWord F b.hom w) ≪≫ slide V P w

theorem pass_zero (b : V.1 ⊗ P ≅ P ⊗ V.1) (w : Word C 0) :
    (pass V b w).hom = b.hom := by
  change 𝟙 _ ≫ b.hom ≫ 𝟙 _ = _
  rw [id_comp, comp_id]

theorem pass_succ (b : V.1 ⊗ P ≅ P ⊗ V.1) (w : Word C (n+1)) :
    (pass V b w).hom =
      (pass V (crossTests b (V.2.β w.1)) w.2).hom := by
  apply (cancel_epi (assocWord F V.1 P w).hom).mp
  rw [pass, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  simp only [pass, assocWord, slide, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    onWord, assoc, Iso.hom_inv_id_assoc, onWord_comp_assoc]
  congr 2
  simp only [crossTests, cross_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.hom_inv_id_assoc]

local notation "I" => 𝟙_ D

/-- Put the coefficient in front of the left-associated input word. -/
def place (B : D) (w : Word C n) :
    product F n B w ≅ B ⊗ product F n (I) w :=
  asIso (onWord F (ρ_ B).inv w) ≪≫ assocWord F B (I) w

/-- The relative half-braiding on the tuple. -/
def wordCross (w : Word C n) : V.1 ⊗ product F n (I) w ≅ product F n (I) w ⊗ V.1 :=
  pass V (ρ_ V.1 ≪≫ (λ_ V.1).symm) w

theorem carry_apply (f : Family F n (I) (I) (I)) (w : Word C n) :
    carry V f w =
      (place (F := F) V.1 w).hom ≫ (wordCross V w).hom ≫ scalarEnd f w ▷ V.1 := by
  simp only [carry, place, wordCross, pass, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    assoc, Iso.hom_inv_id_assoc, onWord_comp_assoc, Iso.inv_hom_id_assoc]

end CatLib.DavydovYetter.Bar
