/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:14:41 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Bifunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Explicit action of the coefficient functor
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

section
variable {n : ℕ} {P R P' R' W Q Q' : D}

/-- Postcompose the last coefficient, leaving the word unchanged. -/
def post (c : Q ⟶ Q') (t : Family F n P R Q) : Family F n P R Q' :=
  fun w => t w ≫ product F n R w ◁ c

theorem prepend_post (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (c : Q ⟶ Q')
    (t : Family F n P R Q) :
    prepend W a b (post c t) = post c (prepend W a b t) := by
  induction n generalizing P P' R R' with
  | zero =>
    funext w
    change a ≫ W ◁ (t w ≫ R ◁ c) ≫ (α_ W R Q').inv ≫ b ▷ Q' =
      (a ≫ W ◁ t w ≫ (α_ W R Q).inv ≫ b ▷ Q) ≫ R' ◁ c
    simp only [whiskerLeft_comp, assoc, associator_inv_naturality_right_assoc,
      whisker_exchange]
  | succ n ih =>
    funext w
    exact congrFun (ih (a ▷ _ ≫ (α_ _ _ _).hom) ((α_ _ _ _).inv ≫ b ▷ _)
      (atHead t w.1)) w.2
end


variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)


theorem read_post (n : ℕ) (A B B' : RelativeCenter F) (f : source p n A ⟶ B) (b : B ⟶ B') :
    read p n A B' (f ≫ b) = post b.f (read p n A B f) := by
  induction n generalizing A with
  | zero =>
    funext w
    change p.unit A.1 ≫ (f.f ≫ b.f) ≫ (λ_ _).inv =
      (p.unit A.1 ≫ f.f ≫ (λ_ _).inv) ≫ (𝟙_ D) ◁ b.f
    simp only [assoc, leftUnitor_inv_naturality, whiskerLeft_comp]
  | succ n ih =>
    funext w
    have e := congrArg (prepend (F.obj w.1) ((p A.1).part.app w.1)
      ((moveUnit F).hom.app w.1)) (ih ((comonad p).obj A) f)
    rw [prepend_post] at e
    exact congrFun e w.2

variable (k : Type*) [CommRing k] [Preadditive D] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D]

local notation "Z" => RelativeCenter F

/-- On families the bifunctor acts by pre- and postcomposition at
the prescribed ends of the word. -/
theorem coefficient_maps (X Y : (Z)ᵒᵖ × Z) (a : X ⟶ Y)
    (n : ℕ) (t : term k X.1.unop X.2 n) :
    (((complexFunctor k p).map a).f n t : term k Y.1.unop Y.2 n).val =
      post a.2.f (change a.1.unop.f (𝟙 (𝟙_ D)) t.val) := by
  rw [complexFunctor_map, comparison_apply, ← assoc, read_post, read_map,
    ← comparison_apply k, LinearEquiv.apply_symm_apply]

end CatLib.DavydovYetter.Bar
