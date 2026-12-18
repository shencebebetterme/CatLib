/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:10:04 +08:00
-/
module

public import CatLib.CategoryTheory.MonadFreeTest
public import CatLib.CategoryTheory.Monoidal.Bimonad.Projection

/-! # Fusion operators and the free algebra adjunction -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

variable (T)

def leftFusion (X Y : C) : T.obj (X ⊗ T.obj Y) ⟶ T.obj X ⊗ T.obj Y :=
  δ T.toFunctor X (T.obj Y) ≫ T.obj X ◁ T.μ.app Y

def rightFusion (X Y : C) : T.obj (T.obj X ⊗ Y) ⟶ T.obj X ⊗ T.obj Y :=
  δ T.toFunctor (T.obj X) Y ≫ T.μ.app X ▷ T.obj Y

def leftFamily (X : C) : CarrierMap T (tensorLeft X ⋙ T.toFunctor) (tensorLeft (T.obj X)) where
  app M := (leftOperator X M).f
  natural {M N} f := by
    change T.map (X ◁ f.f) ≫ δ T.toFunctor X N.A ≫ T.obj X ◁ N.a =
      (δ T.toFunctor X M.A ≫ T.obj X ◁ M.a) ≫ T.obj X ◁ f.f
    rw [← δ_natural_right_assoc,← whiskerLeft_comp,f.h,whiskerLeft_comp,Category.assoc]

def rightFamily (Y : C) : CarrierMap T (tensorRight Y ⋙ T.toFunctor) (tensorRight (T.obj Y)) where
  app M := (rightOperator M Y).f
  natural {M N} f := by
    change T.map (f.f ▷ Y) ≫ δ T.toFunctor N.A Y ≫ N.a ▷ T.obj Y =
      (δ T.toFunctor M.A Y ≫ M.a ▷ T.obj Y) ≫ f.f ▷ T.obj Y
    rw [← δ_natural_left_assoc,← comp_whiskerRight,f.h,comp_whiskerRight,Category.assoc]

theorem left_iff (X : C) :
    (∀ Y, IsIso (leftFusion T X Y)) ↔ (∀ M : T.Algebra, IsIso (leftOperator X M)) := by
  constructor
  · intro h M
    let _ (Y : C) : IsIso ((leftFamily T X).app (T.free.obj Y)) := h Y
    let _ : IsIso (leftOperator X M).f := ((leftFamily T X).iso M).isIso_hom
    exact T.algebra_iso_of_iso (leftOperator X M)
  · intro h Y
    exact T.forget.map_isIso (leftOperator X (T.free.obj Y))

theorem right_iff (Y : C) :
    (∀ X, IsIso (rightFusion T X Y)) ↔ (∀ M : T.Algebra, IsIso (rightOperator M Y)) := by
  constructor
  · intro h M
    let _ (X : C) : IsIso ((rightFamily T Y).app (T.free.obj X)) := h X
    let _ : IsIso (rightOperator M Y).f := ((rightFamily T Y).iso M).isIso_hom
    exact T.algebra_iso_of_iso (rightOperator M Y)
  · intro h X
    exact T.forget.map_isIso (rightOperator (T.free.obj X) Y)

def LeftFusionInvertible := ∀ X Y, IsIso (leftFusion T X Y)
def RightFusionInvertible := ∀ X Y, IsIso (rightFusion T X Y)

theorem leftFusion_iff :
    LeftFusionInvertible T ↔ ∀ X (M : T.Algebra), IsIso (leftOperator X M) :=
  forall_congr' (left_iff T)

theorem rightFusion_iff :
    RightFusionInvertible T ↔ ∀ (M : T.Algebra) Y, IsIso (rightOperator M Y) :=
  forall_comm.trans ((forall_congr' (right_iff T)).trans forall_comm)

end CatLib.Bimonad
