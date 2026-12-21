/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:33:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.LeftHopf
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Comparing the two cofree comodule structures -/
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

theorem free_coaction :
    S.r.rightCoaction (free H X) =
      Δ[H] ▷ X ≫ (α_ H H X).hom ≫ H ◁ S.r.s X ≫ (α_ H X H).inv := by
  change (Δ[H] ▷ X ≫ (α_ H H X).hom) ≫ S.r.s (H ⊗ X) = _
  rw [S.r.tensor,assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,S.comm]

def swap (Y : C) : (H ⊗ X) ⊗ Y ⟶ X ⊗ H ⊗ Y :=
  S.r.s X ▷ Y ≫ (α_ X H Y).hom

@[reassoc] theorem swap_nat {Y Z : C} (f : Y ⟶ Z) :
    (H ⊗ X) ◁ f ≫ S.swap X Z = S.swap X Y ≫ X ◁ H ◁ f := by
  rw [swap,swap,whisker_exchange_assoc,assoc,associator_naturality_right]

theorem swap_counit (Y : C) :
    S.swap X Y ≫ X ◁ scalar H Y = scalar H X ▷ Y := by
  rw [swap,scalar,scalar,assoc,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,S.r.counit]
  monoidal

theorem swap_comul (Y : C) :
    S.step (free H X) Y ≫ S.swap X (H ⊗ Y) =
      S.swap X Y ≫ X ◁ (Δ[H] ▷ Y ≫ (α_ H H Y).hom) := by
  change (S.r.rightCoaction (free H X) ▷ Y ≫ (α_ (H ⊗ X) H Y).hom) ≫ _ = _
  unfold swap
  calc
    _ = 𝟙 _ ⊗≫ (S.r.rightCoaction (free H X) ≫ S.r.s X ▷ H ≫ (α_ X H H).hom) ▷ Y ⊗≫ 𝟙 _ := by
      rw [S.free_coaction]
      monoidal
    _ = _ := by rw [S.free_coaction,assoc,assoc,assoc,assoc,← S.r.comul]; monoidal

theorem transported {W : C} (f : W ⟶ (H ⊗ X) ⊗ M.A)
    (h : f ≫ S.r.first (free H X) M = f ≫ second (free H X) M) :
    (f ≫ S.swap X M.A) ≫ X ◁ (Δ[H] ▷ M.A ≫ (α_ H H M.A).hom) =
      (f ≫ S.swap X M.A) ≫ X ◁ H ◁ co M := by
  change f ≫ S.step (free H X) M.A = f ≫ (H ⊗ X) ◁ co M at h
  rw [assoc,← S.swap_comul,← assoc,h,assoc,S.swap_nat,assoc]

end Cotensor
end CatLib.Bimonad
