/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:58:30 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CentralComponents
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Comonoidal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Evaluation and insertion for the central Hopf monad

The comonoidal maps of GHS (3.21)–(3.22) follow by moving a tensor
factor across the universal crossing.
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

open Bimonad
variable [RigidCategory C] [RigidCategory D]

@[reassoc]
theorem counit_formula (X : C) :
    injection p (𝟙_ D) X ≫ η p.monad.toFunctor =
      (F.obj X)ᘁ ◁ (λ_ (F.obj X)).hom ≫ ε_ (F.obj X) ((F.obj X)ᘁ) := by
  erw [injection, ← mate_post, p.eta_spec]
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

@[reassoc]
theorem comultiplication_formula (V W : D) (X : C) :
    injection p (V ⊗ W) X ≫ δ p.monad.toFunctor V W =
      (F.obj X)ᘁ ◁ ((α_ _ _ _).hom ≫
        V ◁ tensorLeftHomEquiv _ (F.obj X) _ _ (injection p W X) ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv ≫ injection p V X ▷ (p W).obj := by
  have e := tensorLeftHomEquiv_tensor (Y' := (F.obj X)ᘁ) ((p V).part.app X) (𝟙 (p W).obj)
  rw [tensorHom_id, tensorHom_id] at e
  rw [injection_mate, injection]
  erw [← mate_post, p.delta_spec, ← assoc, ← assoc, tensorLeftHomEquiv_symm_naturality, e, assoc]
  rfl

end Inputs
end CatLib.DavydovYetter.Bar
