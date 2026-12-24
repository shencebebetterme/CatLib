/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:05:52 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Slide
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Compatibility between sliding and the initial parameter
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

theorem cross_natural (a : P' ⟶ P) (X : C) :
    (cross V P' X).hom ≫ (a ▷ F.obj X) ▷ V.1 =
      (a ▷ V.1) ▷ F.obj X ≫ (cross V P X).hom := by
  rw [cross_hom, cross_hom, assoc, assoc, ← associator_inv_naturality_left,
    associator_naturality_left_assoc, whisker_exchange_assoc]

theorem cross_prepend (a : P' ⟶ W ⊗ P) (X : C) :
    (cross V P' X).hom ≫ (a ▷ F.obj X ≫ (α_ W P _).hom) ▷ V.1 ≫
        (α_ W _ V.1).hom =
      ((a ▷ V.1 ≫ (α_ W P V.1).hom) ▷ F.obj X ≫ (α_ W _ _).hom) ≫
        W ◁ (cross V P X).hom := by
  rw [comp_whiskerRight, assoc (a ▷ _ ▷ _), ← assoc, cross_natural]
  simp only [cross_hom, comp_whiskerRight, whiskerLeft_comp, assoc]
  monoidal

/-- Whiskering a family on the output side does not disturb a
newly prepended letter. -/
theorem through_prepend (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (t : Family F n P R Q) :
    through V (prepend W a b t) =
      prepend W (a ▷ V.1 ≫ (α_ W P V.1).hom) b (through V t) := by
  induction n generalizing P P' R R' with
  | zero =>
    funext w
    simp only [through_zero, prepend, comp_whiskerRight, whiskerLeft_comp, assoc]
    monoidal
  | succ n ih =>
    funext w
    suffices atHead (through V (prepend W a b t)) w.1 =
        atHead (prepend W (a ▷ V.1 ≫ (α_ W P V.1).hom) b (through V t)) w.1 from
      congrFun this w.2
    rw [through_head, atHead_prepend, ih, change_prepend, comp_id,
      atHead_prepend, through_head, prepend_change, whiskerLeft_id, id_comp, cross_prepend]

end CatLib.DavydovYetter.Bar
