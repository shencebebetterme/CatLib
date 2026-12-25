/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:00:33 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CentralDetermination
public import CatLib.TensorCategory.DavydovYetter.ComonoidalComponents
public import CatLib.TensorCategory.Center.RelativeRigidUnit
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.RelativeIsomorphism
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reading and reconstructing the action on individual inputs

GHS Proposition 3.10. Any dual pair in the source computes the
inverse crossing. The target need not have a chosen dual functor
for the inverse formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}
variable [MonoidalCategory C] [F.Monoidal] (p : HopfDouble.Relative F)
open HopfDouble.Relative Functor.OplaxMonoidal

/-- The inverse in the display after (3.24), with the pairing mapped by `F`. -/
theorem inverse_crossing (b : RelativeHalfBraiding F P) (Y X : C) [ExactPairing Y X] :
    let := mapExactPairing F Y X
    (b.β X).inv =
      (ρ_ _).inv ≫ (F.obj X ⊗ P) ◁ η_ (F.obj Y) (F.obj X) ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ F.obj X ◁ (b.β Y).hom ≫ (α_ _ _ _).inv ≫
          ε_ (F.obj Y) (F.obj X) ▷ P ≫ (λ_ P).hom) ▷ F.obj X := by
  intro h
  rw [← b.cross_evaluation Y X]
  exact ((tensorRightHomEquiv _ (F.obj Y) (F.obj X) P).apply_symm_apply (b.β X).inv).symm

open Bimonad
variable [RigidCategory C] [RigidCategory D]

theorem unique_action (A : RelativeCenter F) :
    ∃! a : (p A.1).obj ⟶ A.1, ∀ X,
      injection p A.1 X ≫ a = (tensorLeftHomEquiv _ (F.obj X) _ _).symm (A.2.β X).hom := by
  refine ⟨((p.centralIso).functor.obj A).a, injection_action p A, ?_⟩
  intro a h
  exact injection_ext p fun X => (h X).trans (injection_action p A X).symm

theorem unique_crossing (M : p.monad.Algebra) :
    ∃! b : RelativeHalfBraiding F M.A, ∀ X,
      (b.β X).hom =
        tensorLeftHomEquiv _ (F.obj X) _ _ (injection p M.A X) ≫ F.obj X ◁ M.a := by
  simp only [injection_mate]
  exact p.centralIso_crossing M

theorem unique_counit :
    ∃! e : (p (𝟙_ D)).obj ⟶ 𝟙_ D, ∀ X,
      injection p (𝟙_ D) X ≫ e =
        (F.obj X)ᘁ ◁ (λ_ (F.obj X)).hom ≫ ε_ (F.obj X) ((F.obj X)ᘁ) := by
  refine ⟨η p.monad.toFunctor, counit_formula p, ?_⟩
  intro e h
  exact injection_ext p fun X => (h X).trans (counit_formula p X).symm

theorem unique_comultiplication (V W : D) :
    ∃! d : (p (V ⊗ W)).obj ⟶ (p V).obj ⊗ (p W).obj, ∀ X,
      injection p (V ⊗ W) X ≫ d =
        (F.obj X)ᘁ ◁ ((α_ _ _ _).hom ≫
          V ◁ tensorLeftHomEquiv _ (F.obj X) _ _ (injection p W X) ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv ≫ injection p V X ▷ (p W).obj := by
  refine ⟨δ p.monad.toFunctor V W, comultiplication_formula p V W, ?_⟩
  intro d h
  exact injection_ext p fun X => (h X).trans (comultiplication_formula p V W X).symm

end Inputs
end CatLib.DavydovYetter.Bar
