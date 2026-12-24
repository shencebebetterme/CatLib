/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:14:13 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Complex
public import CatLib.CategoryTheory.Homological.Bar.Bifunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Functoriality in both central coefficients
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

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)

local notation "Z" => RelativeCenter F

/-- The bar complex in the universe of the multilinear cochains. -/
abbrev barFunctor : (Z)ᵒᵖ × Z ⥤ CochainComplex (ModuleCat.{max u v} k) ℕ :=
  CatLib.Bar.bifunctor (comonad p).ε k ⋙ (ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _

/-- Pullback and pushforward of cochains in their two central coefficients. -/
def complexFunctor : (Z)ᵒᵖ × Z ⥤ CochainComplex (ModuleCat.{max u v} k) ℕ :=
  (barFunctor k p).copyObj (fun X => complex k p X.1.unop X.2)
    (fun X => comparisonIso k p X.1.unop X.2)

def naturalComparison : barFunctor k p ≅ complexFunctor k p :=
  (barFunctor k p).isoCopyObj _ (fun X => comparisonIso k p X.1.unop X.2)

/-- Gainutdinov–Haferkamp–Schweigert, Corollary 3.12. -/
def cohomologyFunctor (n : ℕ) : (Z)ᵒᵖ × Z ⥤ ModuleCat.{max u v} k :=
  complexFunctor k p ⋙ HomologicalComplex.homologyFunctor _ _ n

open Opposite

theorem cohomologyFunctor_obj (A B : Z) (n : ℕ) :
    (cohomologyFunctor k p n).obj (op A, B) = (complex k p A B).homology n := rfl

theorem complexFunctor_map (X Y : (Z)ᵒᵖ × Z) (a : X ⟶ Y)
    (n : ℕ) (t : term k X.1.unop X.2 n) :
    ((complexFunctor k p).map a).f n t =
      comparison k p n Y.1.unop Y.2
        ((CatLib.Bar.power (comonad p).toFunctor (n+1)).map a.1.unop ≫
          (comparison k p n X.1.unop X.2).symm t ≫ a.2) := by
  rw [← assoc]
  rfl

end CatLib.DavydovYetter.Bar
