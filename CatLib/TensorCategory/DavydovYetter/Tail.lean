/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:08:27 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Merge
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Moving an extra parameter through the tail of the differential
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

open Functor.LaxMonoidal Functor.OplaxMonoidal
variable {n : ℕ} {P R Q P' R' P'' R'' W : D}


theorem atHead_prepend (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R')
    (t : Family F (n+1) P R Q) (X : C) :
    atHead (prepend W a b t) X =
      prepend W (a ▷ _ ≫ (α_ W P _).hom) ((α_ W R _).inv ≫ b ▷ _) (atHead t X) := rfl

variable [MonoidalCategory C] [F.Monoidal] [Preadditive D] (B : RelativeCenter F)

theorem remaining_head (t : Family F (n+1) P R B.1) (X Y : C) :
    atHead (atHead (remaining B t) X) Y =
      change ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
        (R ◁ δ F X Y ≫ (α_ R _ _).inv) (atHead t (X ⊗ Y)) -
      atHead (remaining B (atHead t X)) Y := rfl

variable [MonoidalPreadditive D]

theorem remaining_prepend (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R')
    (t : Family F n P R B.1) :
    remaining B (prepend W a b t) = prepend W a b (remaining B t) := by
  induction n generalizing P P' R R' with
  | zero =>
    funext w
    let X := F.obj w.1
    change (a ≫ W ◁ t w.2 ≫ (α_ W R B.1).inv ≫ b ▷ B.1) ▷ X ≫
      (α_ R' B.1 X).hom ≫ R' ◁ (B.2.β w.1).hom ≫ (α_ R' X B.1).inv =
      (a ▷ X ≫ (α_ W P X).hom) ≫ W ◁ (t w.2 ▷ X ≫ (α_ R B.1 X).hom ≫
        R ◁ (B.2.β w.1).hom ≫ (α_ R X B.1).inv) ≫
        (α_ W _ _).inv ≫ ((α_ W R X).inv ≫ b ▷ X) ▷ B.1
    simp only [comp_whiskerRight, assoc]
    rw [associator_naturality_left_assoc b, ← whisker_exchange_assoc b]
    monoidal
  | succ n ih =>
    funext w
    suffices atHead (atHead (remaining B (prepend W a b t)) w.1) w.2.1 =
        atHead (atHead (prepend W a b (remaining B t)) w.1) w.2.1 from congrFun this w.2.2
    rw [remaining_head, atHead_prepend, atHead_prepend, ih, atHead_prepend,
      atHead_prepend, atHead_prepend, remaining_head, prepend_sub, prepend_merge]

end CatLib.DavydovYetter.Bar
