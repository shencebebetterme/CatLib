/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:25:36 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Carry
public import CatLib.TensorCategory.DavydovYetter.ProductFormula
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Sliding a coefficient past two successive blocks of inputs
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

theorem post_concat (a : Q ⟶ W) (f : Family F n B (𝟙_ D) Q)
    (g : Family F m P R B) :
    post a (concat f g) = concat (post a f) g := by
  induction m generalizing P R with
  | zero => exact (prepend_post _ _ _ _).symm
  | succ m ih =>
    funext w
    exact congrFun (ih (atHead g w.1)) w.2

theorem concat_post (a : B ⟶ W) (f : Family F n W (𝟙_ D) Q) (g : Family F m P R B) :
    concat f (post a g) = concat (change a (𝟙 _) f) g := by
  induction m generalizing P R with
  | zero =>
    rw [concat_zero, concat_zero, prepend_change, whiskerLeft_id, id_comp]
    rfl
  | succ m ih =>
    funext w
    exact congrFun (ih (atHead g w.1)) w.2

theorem change_concat (a : P' ⟶ P) (f : Family F n B (𝟙_ D) Q) (g : Family F m P R B) :
    change a (𝟙 _) (concat f g) = concat f (change a (𝟙 _) g) := by
  induction m generalizing P R P' with
  | zero =>
    rw [concat_zero, concat_zero, change_prepend, comp_id, change_source]
    rfl
  | succ m ih =>
    funext w
    simp only [change, id_whiskerRight]
    exact congrFun (ih (a ▷ F.obj w.1) (atHead g w.1)) w.2

variable [MonoidalCategory C] [F.Monoidal] (V : RelativeCenter F)

/-- Cross the appended coefficient through each block in turn. -/
theorem through_concat (f : Family F n B (𝟙_ D) Q) (g : Family F m P R B) :
    through V (concat f g) = concat (through V f) (through V g) := by
  induction m generalizing P R with
  | zero => rw [concat_zero, concat_zero, through_prepend, through_zero]
  | succ m ih =>
    funext w
    suffices atHead (n := n+m) (through V (concat f g)) w.1 =
        atHead (n := n+m) (concat (through V f) (through V g)) w.1 from congrFun this w.2
    erw [through_head, concat_head, concat_head, through_head, ih, change_concat]

end CatLib.DavydovYetter.Bar
