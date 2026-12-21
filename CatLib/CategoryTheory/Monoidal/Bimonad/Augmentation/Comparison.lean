/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:06:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Bialgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The regular comparison is compatible with the monad and augmentation -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal MonadAlgebras
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsBimonad T]
set_option maxHeartbeats 650000
namespace Regular
variable (a : Regular T)
local notation "A" => T.free.obj (𝟙_ C)
local notation "H" => T.obj (𝟙_ C)
local notation "ι" => T.η.app (𝟙_ C)
local notation "F" => a.toAugmentation.trivial
local notation "d" => diagonal T
local notation "p" => η T.toFunctor

def uIso (X : C) : T.obj X ≅ H ⊗ X := T.forget.mapIso (a.comparison X)

@[reassoc] theorem u_natural {X Y : C} (f : X ⟶ Y) :
    T.map f ≫ (a.u Y).f = (a.u X).f ≫ H ◁ f := by
  suffices h : T.free.map f ≫ a.u Y = a.u X ≫ A ◁ a.map f from congrArg Monad.Algebra.Hom.f h
  apply free_ext
  change T.η.app X ≫ T.map f ≫ (a.u Y).f = T.η.app X ≫ (a.u X).f ≫ H ◁ f
  erw [← assoc,← T.unit_naturality C,assoc,a.u_unit,a.u_unit_assoc,← whisker_exchange,
    leftUnitor_inv_naturality_assoc]

def normalForm : T.toFunctor ≅ tensorLeft H :=
  NatIso.ofComponents a.uIso (fun f => a.u_natural f)

@[reassoc] theorem u_mul (X : C) :
    T.μ.app X ≫ (a.u X).f =
      (a.u (T.obj X)).f ≫ H ◁ (a.u X).f ≫ (α_ H H X).inv ≫ a.m ▷ X := by
  suffices h : action (T.free.obj X) ≫ a.u X = a.u (T.obj X) ≫
      A ◁ (a.map (a.u X).f ≫ (a.pair H X).hom) ≫ (α_ A (F H) (F X)).inv ≫ a.product ▷ F X by
    have t := congrArg Monad.Algebra.Hom.f h
    change T.μ.app X ≫ (a.u X).f = (a.u (T.obj X)).f ≫ H ◁ ((a.u X).f ≫ 𝟙 _) ≫
      (α_ H H X).inv ≫ a.m ▷ X at t
    erw [comp_id] at t
    exact t
  apply free_ext
  change T.η.app (T.obj X) ≫ T.μ.app X ≫ (a.u X).f =
    T.η.app (T.obj X) ≫ (a.u (T.obj X)).f ≫ H ◁ ((a.u X).f ≫ 𝟙 _) ≫
      (α_ H H X).inv ≫ a.m ▷ X
  erw [comp_id,T.left_unit_assoc,a.u_unit_assoc,← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,← comp_whiskerRight,a.one_m]
  monoidal

theorem u_augmentation (X : C) : (a.u X).f ≫ p ▷ X ≫ (λ_ X).hom = a.e.app X := by
  suffices h : a.u X ≫ η T.free ▷ F X ≫ (λ_ (F X)).hom = action (F X) from
    congrArg Monad.Algebra.Hom.f h
  apply free_ext
  change T.η.app X ≫ (a.u X).f ≫ p ▷ X ≫ (λ_ X).hom = T.η.app X ≫ a.e.app X
  erw [a.u_unit_assoc,← comp_whiskerRight_assoc,IsBimonad.unit_one,id_whiskerRight,
    id_comp,Iso.inv_hom_id,a.unit]
  rfl

theorem u_one : (a.u (𝟙_ C)).f = (ρ_ H).inv := by
  change T.map (λ_ (𝟙_ C)).inv ≫ δ T.toFunctor _ _ ≫ H ◁ a.e.app (𝟙_ C) = _
  rw [a.one,unitors_inv_equal]
  exact (right_unitality T.toFunctor (𝟙_ C)).symm

end Regular
end CatLib.Bimonad
