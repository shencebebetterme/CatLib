/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:28:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Triple
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The regular comodule is a two-sided unit for cotensor products -/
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
variable (M : Comodule H)

def unit (H : C) [ComonObj H] : Comodule H where
  A := H
  a := Δ[H]
  counit := by
    change Δ[H] ≫ ε[H] ▷ H ≫ (λ_ H).hom = 𝟙 _
    rw [← assoc,ComonObj.counit_comul,Iso.inv_hom_id]
  coassoc := (ComonObj.comul_assoc H).symm

theorem right_unit : S.r.rightCoaction (unit H) = Δ[H] := S.comm

theorem right_assoc :
    S.r.rightCoaction M ≫ S.r.rightCoaction M ▷ H ≫ (α_ _ _ _).hom =
      S.r.rightCoaction M ≫ M.A ◁ Δ[H] := by
  conv_lhs =>
    rhs
    lhs
    change (co M ≫ S.r.s M.A) ▷ H
  rw [comp_whiskerRight,assoc,S.r.bicomodule_assoc S.comm]
  change co M ≫ H ◁ (co M ≫ S.r.s M.A) ≫ _ = (co M ≫ S.r.s M.A) ≫ _
  rw [whiskerLeft_comp,assoc,coassoc_assoc,assoc,S.r.comul]

theorem left_balance : co M ≫ S.r.first (unit H) M = co M ≫ second (unit H) M := by
  rw [first,S.right_unit]
  exact (coassoc M).symm

def leftInv : M ⟶ S.obj (unit H) M :=
  S.lift (co M) (S.left_balance M) (coassoc M)

def rightInv : M ⟶ S.obj M (unit H) :=
  S.lift (S.r.rightCoaction M) (S.right_assoc M) (by
    change _ = S.r.rightCoaction M ≫ outer M H
    rw [outer,S.r.bicomodule_assoc S.comm,Iso.inv_hom_id,comp_id])

@[reassoc] theorem leftInv_i : (S.leftInv M).f ≫ S.i (unit H) M = co M :=
  (S.p _ _).fac _ _

@[reassoc] theorem rightInv_i : (S.rightInv M).f ≫ S.i M (unit H) = S.r.rightCoaction M :=
  (S.p _ _).fac _ _

def eraseL : H ⊗ M.A ⟶ M.A := ε[H] ▷ M.A ≫ (λ_ _).hom
def eraseR : M.A ⊗ H ⟶ M.A := M.A ◁ ε[H] ≫ (ρ_ _).hom

theorem erase_left :
    S.i (unit H) M ≫ eraseL M ≫ co M = S.i (unit H) M := by
  have t : S.i (unit H) M ≫ Δ[H] ▷ M.A ≫ (α_ H H M.A).hom =
      S.i (unit H) M ≫ H ◁ co M := by
    have h := S.condition (unit H) M
    rw [first,S.right_unit] at h
    exact h
  rw [eraseL,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,← assoc,← t,
    assoc,assoc,← associator_naturality_left_assoc,← comp_whiskerRight_assoc,
    ComonObj.counit_comul]
  monoidal

theorem erase_right :
    S.i M (unit H) ≫ eraseR M ≫ S.r.rightCoaction M = S.i M (unit H) := by
  have t : S.i M (unit H) ≫ S.r.rightCoaction M ▷ H ≫ (α_ _ _ _).hom =
      S.i M (unit H) ≫ M.A ◁ Δ[H] := S.condition _ _
  rw [eraseR,assoc,← rightUnitor_naturality,whisker_exchange_assoc]
  have w := congrArg (· ≫ (M.A ⊗ H) ◁ ε[H] ≫ (ρ_ _).hom)
    (show S.i M (unit H) ≫ S.r.rightCoaction M ▷ H =
      S.i M (unit H) ≫ M.A ◁ Δ[H] ≫ (α_ _ _ _).inv by
      rw [← assoc,← t,assoc,assoc,Iso.hom_inv_id,comp_id])
  simp only [assoc] at w
  rw [w,← associator_inv_naturality_right_assoc,← whiskerLeft_comp_assoc]
  erw [ComonObj.comul_counit H]
  monoidal

def leftUnitor (S : Cotensor H) (M : Comodule H) : S.obj (unit H) M ≅ M :=
  (Comonad.Coalgebra.isoMk (A := M) (B := S.obj (unit H) M) {
    hom := (S.leftInv M).f
    inv := S.i (unit H) M ≫ eraseL M
    hom_inv_id := by rw [S.leftInv_i_assoc]; exact M.counit
    inv_hom_id := by
      rw [← cancel_mono (S.i (unit H) M),assoc,assoc,S.leftInv_i,S.erase_left,id_comp] }
    (S.leftInv M).h).symm

def rightUnitor (S : Cotensor H) (M : Comodule H) : S.obj M (unit H) ≅ M :=
  (Comonad.Coalgebra.isoMk (A := M) (B := S.obj M (unit H)) {
    hom := (S.rightInv M).f
    inv := S.i M (unit H) ≫ eraseR M
    hom_inv_id := by
      rw [S.rightInv_i_assoc,eraseR,← assoc,S.r.right_counital,Iso.inv_hom_id]
    inv_hom_id := by
      rw [← cancel_mono (S.i M (unit H)),assoc,assoc,S.rightInv_i,S.erase_right,id_comp] }
    (S.rightInv M).h).symm

end Cotensor
end CatLib.Bimonad
