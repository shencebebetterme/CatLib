/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:22:25 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ThroughPrepend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Functoriality of crossings and changes of coefficient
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

@[reassoc]
theorem onWord_comp (a : P ⟶ R) (b : R ⟶ Q) (w : Word C n) :
    onWord F a w ≫ onWord F b w = onWord F (a ≫ b) w := by
  induction n generalizing P R Q with
  | zero => rfl
  | succ n ih =>
    rw [onWord, onWord, onWord, comp_whiskerRight]
    exact ih _ _ w.2

theorem onWord_id (P : D) (w : Word C n) :
    onWord F (𝟙 P) w = 𝟙 _ := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [onWord, id_whiskerRight]
    exact ih _ w.2

variable [MonoidalCategory C] [F.Monoidal] (V : RelativeCenter F)

@[reassoc]
theorem slide_natural (a : P ⟶ R) (w : Word C n) :
    (slide V P w).hom ≫ onWord F a w ▷ V.1 =
      onWord F (a ▷ V.1) w ≫ (slide V R w).hom := by
  induction n generalizing P R with
  | zero => exact (id_comp _).trans (comp_id _).symm
  | succ n ih =>
    simp only [slide, Iso.trans_hom, asIso_hom, onWord, assoc]
    rw [ih, onWord_comp_assoc, onWord_comp_assoc, cross_natural]

theorem through_change (a : P' ⟶ P) (t : Family F n P R Q) :
    through V (change a (𝟙 _) t) =
      change (a ▷ V.1) (𝟙 _) (through V t) := by
  funext w
  simp only [through, change_source, comp_whiskerRight, assoc, slide_natural_assoc]

theorem through_post (a : Q ⟶ B) (t : Family F n P R Q) :
    through V (post a t) = post (a ▷ V.1) (through V t) := by
  funext w
  simp only [through, post, comp_whiskerRight, assoc, associator_naturality_middle]

end CatLib.DavydovYetter.Bar
