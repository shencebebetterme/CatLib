/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:05:04 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Linearity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Two successive left tensor factors in a multilinear family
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

/-- Replace two successive prefixes by their tensor product. -/
theorem prepend_prepend {V : D}
    (a : P'' ⟶ W ⊗ P') (b : W ⊗ R' ⟶ R'')
    (c : P' ⟶ V ⊗ P) (d : V ⊗ R ⟶ R') (t : Family F n P R Q) :
    prepend W a b (prepend V c d t) =
      prepend (W ⊗ V) (a ≫ W ◁ c ≫ (α_ W V P).inv)
        ((α_ W V R).hom ≫ W ◁ d ≫ b) t := by
  induction n generalizing P R P' R' P'' R'' with
  | zero =>
    funext w
    change a ≫ W ◁ (c ≫ V ◁ t w ≫ (α_ V R Q).inv ≫ d ▷ Q) ≫
      (α_ W R' Q).inv ≫ b ▷ Q = (_ ≫ _ ≫ _) ≫ (W ⊗ V) ◁ t w ≫ (α_ _ _ _).inv ≫ _ ▷ Q
    monoidal
  | succ n ih =>
    funext w
    let X := F.obj w.1
    have e := ih (a ▷ X ≫ (α_ W P' X).hom) ((α_ W R' X).inv ≫ b ▷ X)
      (c ▷ X ≫ (α_ V P X).hom) ((α_ V R X).inv ≫ d ▷ X) (atHead t w.1)
    refine (congrFun e w.2).trans ?_
    change prepend (W ⊗ V) _ _ (atHead t w.1) w.2 =
      prepend (W ⊗ V) ((_ ≫ _ ≫ _) ▷ X ≫ (α_ _ _ _).hom)
        ((α_ _ _ _).inv ≫ (_ ≫ _ ≫ _) ▷ X) (atHead t w.1) w.2
    refine congrFun (congrArg₂ (fun u v => prepend (W ⊗ V) u v (atHead t w.1)) ?_ ?_) w.2 <;>
      monoidal

variable [Preadditive D] [MonoidalPreadditive D]

theorem prepend_sub (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (s t : Family F n P R Q) :
    prepend W a b (s - t) = prepend W a b s - prepend W a b t := by
  rw [eq_sub_iff_add_eq, ← prepend_add, sub_add_cancel]

end CatLib.DavydovYetter.Bar
