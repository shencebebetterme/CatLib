/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:54:49 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.MultilinearCochains
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Changing parameters in a family of multilinear maps

These identities do not assume naturality, and include the empty
word. In particular they can be used before identifying a family
with a morphism out of a coend.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable {n : ℕ} {P R Q P' R' P'' R'' W : D}

theorem change_prepend (x : P'' ⟶ P') (y : R' ⟶ R'')
    (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (t : Family F n P R Q) :
    change x y (prepend W a b t) = prepend W (x ≫ a) (b ≫ y) t := by
  induction n generalizing P R P' R' P'' R'' with
  | zero =>
    funext w
    simp only [change, prepend, comp_whiskerRight, assoc]
  | succ n ih =>
    funext w
    let X := F.obj w.1
    have e := ih (x ▷ X) (y ▷ X) (a ▷ X ≫ (α_ W P X).hom)
      ((α_ W R X).inv ≫ b ▷ X) (atHead t w.1)
    simp only [assoc] at e
    simp only [change, prepend, comp_whiskerRight, assoc]
    exact congrFun e w.2

theorem prepend_change (a : P'' ⟶ W ⊗ P') (b : W ⊗ R' ⟶ R'')
    (x : P' ⟶ P) (y : R ⟶ R') (t : Family F n P R Q) :
    prepend W a b (change x y t) = prepend W (a ≫ W ◁ x) (W ◁ y ≫ b) t := by
  induction n generalizing P R P' R' P'' R'' with
  | zero =>
    funext w
    simp only [change, prepend, whiskerLeft_comp, comp_whiskerRight, assoc,
      associator_inv_naturality_middle_assoc]
  | succ n ih =>
    funext w
    let X := F.obj w.1
    have e := ih (a ▷ X ≫ (α_ W P' X).hom) ((α_ W R' X).inv ≫ b ▷ X)
      (x ▷ X) (y ▷ X) (atHead t w.1)
    simp only [assoc, associator_inv_naturality_middle_assoc] at e
    simp only [change, prepend, comp_whiskerRight, assoc, associator_naturality_middle]
    exact congrFun e w.2

theorem prepend_slide {V : D} (x : W ⟶ V) (a : P' ⟶ W ⊗ P) (b : V ⊗ R ⟶ R')
    (t : Family F n P R Q) :
    prepend V (a ≫ x ▷ P) b t = prepend W a (x ▷ R ≫ b) t := by
  induction n generalizing P R P' R' with
  | zero =>
    funext w
    simp only [prepend, assoc, comp_whiskerRight]
    erw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
    rfl
  | succ n ih =>
    funext w
    let X := F.obj w.1
    have e := ih (a ▷ X ≫ (α_ W P X).hom) ((α_ V R X).inv ≫ b ▷ X) (atHead t w.1)
    simp only [assoc, associator_inv_naturality_left_assoc] at e
    simp only [prepend, assoc, comp_whiskerRight, associator_naturality_left]
    exact congrFun e w.2

end CatLib.DavydovYetter.Bar
