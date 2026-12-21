/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:01:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Regular
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The lax half-braiding of a regular augmentation -/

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

def s (X : C) : H ⊗ X ⟶ X ⊗ H := (a.σ X).f

@[reassoc] theorem s_one (X : C) :
    ι ▷ X ≫ a.s X = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ ι := a.σ_one X

@[reassoc] theorem natural {X Y : C} (f : X ⟶ Y) :
    H ◁ f ≫ a.s Y = a.s X ≫ f ▷ H := by
  suffices h : A ◁ a.map f ≫ a.σ Y = a.σ X ≫ a.map f ▷ A from congrArg Monad.Algebra.Hom.f h
  apply a.ext
  change ι ▷ X ≫ H ◁ f ≫ a.s Y = ι ▷ X ≫ a.s X ≫ f ▷ H
  erw [← whisker_exchange_assoc,a.s_one,a.s_one_assoc,whisker_exchange,
    leftUnitor_naturality_assoc,rightUnitor_inv_naturality_assoc]

theorem s_unit : a.s (𝟙_ C) = (ρ_ H).hom ≫ (λ_ H).inv := by
  suffices h : a.σ (𝟙_ C) =
      A ◁ a.unitIso.hom ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫ a.unitIso.inv ▷ A by
    have t := congrArg Monad.Algebra.Hom.f h
    change a.s (𝟙_ C) = H ◁ 𝟙 (𝟙_ C) ≫ (ρ_ H).hom ≫ (λ_ H).inv ≫ 𝟙 (𝟙_ C) ▷ H at t
    simpa using t
  apply a.ext
  change ι ▷ (𝟙_ C) ≫ a.s (𝟙_ C) =
    ι ▷ (𝟙_ C) ≫ H ◁ 𝟙 (𝟙_ C) ≫ (ρ_ H).hom ≫ (λ_ H).inv ≫ 𝟙 (𝟙_ C) ▷ H
  rw [a.s_one,whiskerLeft_id,id_comp,id_whiskerRight,comp_id,rightUnitor_naturality_assoc,
    leftUnitor_inv_naturality]
  monoidal

theorem s_tensor (X Y : C) :
    a.s (X ⊗ Y) = (α_ H X Y).inv ≫ a.s X ▷ Y ≫ (α_ X H Y).hom ≫
      X ◁ a.s Y ≫ (α_ X Y H).inv := by
  suffices h : a.σ (X ⊗ Y) ≫ (a.pair X Y).hom ▷ A =
      A ◁ (a.pair X Y).hom ≫ (α_ A (F X) (F Y)).inv ≫ a.σ X ▷ F Y ≫
        (α_ _ _ _).hom ≫ F X ◁ a.σ Y ≫ (α_ _ _ _).inv by
    have t := congrArg Monad.Algebra.Hom.f h
    change a.s (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ▷ H =
      H ◁ 𝟙 (X ⊗ Y) ≫ (α_ H X Y).inv ≫ a.s X ▷ Y ≫ (α_ X H Y).hom ≫
        X ◁ a.s Y ≫ (α_ X Y H).inv at t
    simpa using t
  apply a.ext
  change ι ▷ (X ⊗ Y) ≫ a.s (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ▷ H =
    ι ▷ (X ⊗ Y) ≫ H ◁ 𝟙 (X ⊗ Y) ≫ (α_ H X Y).inv ≫ a.s X ▷ Y ≫ (α_ X H Y).hom ≫
        X ◁ a.s Y ≫ (α_ X Y H).inv
  rw [id_whiskerRight,comp_id,whiskerLeft_id,id_comp,a.s_one,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,a.s_one,comp_whiskerRight,comp_whiskerRight,assoc,assoc,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,a.s_one,whiskerLeft_comp,
    whiskerLeft_comp,assoc,assoc,associator_inv_naturality_right]
  monoidal

end Regular
end CatLib.Bimonad
