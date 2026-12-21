/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:31:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Monoidal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Cotensoring on the right with a cofree comodule -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)
variable (M : Comodule H) (X : C)

abbrev free (H X : C) [ComonObj H] : Comodule H := (tensorComonad H).cofree.obj X

def step : M.A ⊗ X ⟶ M.A ⊗ H ⊗ X :=
  S.r.rightCoaction M ▷ X ≫ (α_ M.A H X).hom

theorem step_assoc : S.step M X ≫ S.step M (H ⊗ X) =
    S.step M X ≫ M.A ◁ (Δ[H] ▷ X ≫ (α_ H H X).hom) := by
  unfold step
  calc
    _ = 𝟙 _ ⊗≫ (S.r.rightCoaction M ≫ S.r.rightCoaction M ▷ H ≫
        (α_ M.A H H).hom) ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [S.right_assoc]; monoidal

theorem step_counit : S.step M X ≫ M.A ◁ scalar H X = 𝟙 _ := by
  rw [step,scalar,assoc,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,S.r.right_counital]
  monoidal

theorem step_nat {X Y : C} (f : X ⟶ Y) :
    M.A ◁ f ≫ S.step M Y = S.step M X ≫ M.A ◁ H ◁ f := by
  rw [step,step,whisker_exchange_assoc,associator_naturality_right,assoc]

theorem recover_left :
    S.i M (free H X) ≫ M.A ◁ scalar H X ≫ S.step M X = S.i M (free H X) := by
  have w : S.i M (free H X) ≫ S.step M (H ⊗ X) =
      S.i M (free H X) ≫ M.A ◁ (Δ[H] ▷ X ≫ (α_ H H X).hom) := S.condition _ _
  have c : (Δ[H] ▷ X ≫ (α_ H H X).hom) ≫ H ◁ scalar H X = 𝟙 _ :=
    (tensorComonad H).right_counit X
  rw [S.step_nat,← assoc]
  erw [w,assoc,← whiskerLeft_comp,c,whiskerLeft_id,comp_id]

def leftOperator : (S.obj M (free H X)).A ⟶ M.A ⊗ X :=
  S.i M (free H X) ≫ M.A ◁ scalar H X

def leftIso : (S.obj M (free H X)).A ≅ M.A ⊗ X where
  hom := S.leftOperator M X
  inv := (S.p M (free H X)).lift (S.step M X) (S.step_assoc M X)
  hom_inv_id := by
    rw [← cancel_mono (S.p M (free H X)).incl,assoc,Product.fac,id_comp,leftOperator,assoc,
      S.recover_left]
  inv_hom_id := by rw [leftOperator]; exact ((S.p _ _).fac_assoc _ _ _).trans (S.step_counit M X)

instance : IsIso (S.leftOperator M X) := inferInstanceAs (IsIso (S.leftIso M X).hom)

end Cotensor
end CatLib.Bimonad
