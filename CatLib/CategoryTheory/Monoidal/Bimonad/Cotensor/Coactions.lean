/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:21:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Pair
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Comodule structure on the cotensor diagram -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced

namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

def co (M : Comodule H) : M.A ⟶ H ⊗ M.A := M.a

@[reassoc] theorem coassoc (M : Comodule H) :
    co M ≫ H ◁ co M = co M ≫ Δ[H] ▷ M.A ≫ (α_ _ _ _).hom := M.coassoc.symm

@[reassoc] theorem bicomodule (h : Δ[H] ≫ r.s H = Δ[H]) (M : Comodule H) :
    r.rightCoaction M ≫ co M ▷ H =
      co M ≫ H ◁ r.rightCoaction M ≫ (α_ H M.A H).inv := by
  change (co M ≫ r.s M.A) ≫ co M ▷ H =
    co M ≫ H ◁ (co M ≫ r.s M.A) ≫ (α_ H M.A H).inv
  have t := r.natural (show M.A ⟶ H ⊗ M.A from co M)
  rw [assoc,← t,r.tensor,coassoc_assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,h,
    whiskerLeft_comp,assoc,coassoc_assoc]

def outer (M : Comodule H) (Y : C) : M.A ⊗ Y ⟶ H ⊗ M.A ⊗ Y :=
  co M ▷ Y ≫ (α_ H M.A Y).hom

theorem outer_counit (M : Comodule H) (Y : C) :
    outer M Y ≫ ε[H] ▷ (M.A ⊗ Y) ≫ (λ_ _).hom = 𝟙 _ := by
  rw [outer,assoc,← associator_naturality_left_assoc,← comp_whiskerRight_assoc,show co M ≫ ε[H] ▷ M.A = _ from counital M]
  monoidal

theorem outer_assoc (M : Comodule H) (Y : C) :
    outer M Y ≫ H ◁ outer M Y = outer M Y ≫ Δ[H] ▷ (M.A ⊗ Y) ≫ (α_ _ _ _).hom := by
  unfold outer
  calc
    _ = 𝟙 _ ⊗≫ (co M ≫ H ◁ co M) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [coassoc]; monoidal

theorem outer_first (h : Δ[H] ≫ r.s H = Δ[H]) (M N : Comodule H) :
    outer M N.A ≫ H ◁ r.first M N = r.first M N ≫ outer M (H ⊗ N.A) := by
  unfold first outer
  symm
  calc
    _ = 𝟙 _ ⊗≫ (r.rightCoaction M ≫ co M ▷ H) ▷ N.A ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [r.bicomodule h]; monoidal

theorem outer_second (M N : Comodule H) :
    outer M N.A ≫ H ◁ second M N = second M N ≫ outer M (H ⊗ N.A) := by
  rw [outer,outer,second,whisker_exchange_assoc,assoc,associator_naturality_right]

end LaxCentralCoalgebra
end CatLib.Bimonad
