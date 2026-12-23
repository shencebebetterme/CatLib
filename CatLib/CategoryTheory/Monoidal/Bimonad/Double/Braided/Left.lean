/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:58:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Augment
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Antipodes
public import CatLib.CategoryTheory.Monoidal.Bimonad.FusionRigidity

/-! # Left representation by the coend Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Centralizer Bimonad
variable {T : Monad C} [BraidedCategory C]
variable [IsBimonad T] [RightRigidCategory C] (P : Centralizer T.toFunctor)
local notation "H" => Universal.obj (P (𝟙_ C))

def augmented : Augmented C := ⟨P.oplaxMonad,aug P⟩

theorem regular : Augmented.regular C (augmented P) := by
  intro X
  change IsIso ((aug P).u X)
  have e : ((aug P).u X).f = ((P X).iso (left (atUnit P) X)).hom := by
    apply (P X).hom_ext
    intro A
    exact (aug_u P X A).trans (P.comparison_spec (left (atUnit P)) X A).symm
  have : IsIso (P.oplaxMonad.forget.map ((aug P).u X)) := by
    rw [Monad.forget_map,e]
    infer_instance
  exact isIso_of_reflects_iso _ P.oplaxMonad.forget

def algebra : CentralBialg C := (augmented P).central (regular P)

theorem standard : (algebra P).Standard :=
  ((augmented P).compatible_central (regular P)).mp (compatible P)

def represented : Comparison P.oplaxMonad (algebra P).realize.T :=
  let e := (augmented P).comparison (regular P)
  ⟨(augmented P).monadIso (regular P),e.hom.tensor,e.hom.counit⟩

theorem left_formula (X A : C) :
    (P X).part.app A ≫ T.obj A ◁ (represented P).i.hom.app X =
      (β_ A X).inv ≫ (atUnit P).part.app A ▷ X ≫ (α_ _ _ _).hom := aug_u P X A

variable [LeftRigidCategory C]

theorem algebra_hopf (l : LeftFusionInvertible T) (r : RightFusionInvertible T) :
    (algebra P).IsHopf := by
  have i : LeftFusionInvertible P.oplaxMonad :=
    (left_unary_iff _).mp ⟨P.antipodeR ((right_unary_iff T).mpr r).some⟩
  have j : RightFusionInvertible P.oplaxMonad :=
    (right_unary_iff _).mp ⟨P.antipodeL ((left_unary_iff T).mpr l).some⟩
  let e := (augmented P).comparison (regular P)
  exact ((algebra P).criterion.1.trans (algebra P).criterion.2).mp
    ⟨(Augmented.left_iff_iso e).mp i,(Augmented.right_iff_iso e).mp j⟩

open scoped HopfObj

theorem hopf (l : LeftFusionInvertible T) (r : RightFusionInvertible T) :
    ∃ _ : HopfObj (algebra P).X, IsIso 𝒮[(algebra P).X] := by
  obtain ⟨_,S,h,i⟩ := algebra_hopf P l r
  exact ⟨(algebra P).standardHopf (standard P) h,i⟩

end Braided
end CatLib.HopfDouble
