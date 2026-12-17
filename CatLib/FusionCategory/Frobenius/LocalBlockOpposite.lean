/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:36:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockAction

/-! # Right duality swaps the two endpoints of a multifusion block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

variable [Simple V]

/-- Moving the idempotent of the supporting summand across a cap
takes right support on J to left support on J*. -/
theorem dual_row {J : A} (hj : column v J) : IsIso (v.i ▷ (Jᘁ : A)) := by
  let Y := (Jᘁ : A)
  let z := v.r ≫ v.i
  have h : unitComponent ℂ v (End.of z) = 1 := by
    apply smul_left_injective ℂ (id_nonzero V)
    simpa [z] using unitComponent_spec ℂ v z
  let cap := ε_ J Y
  have le := leftUnitAction_naturality z cap
  have re := rightUnitAction_naturality z cap
  rw [rightUnitAction_tensor, rightUnitAction_of_column ℂ v hj, rightUnitAction_unit,
    h, one_smul, whiskerLeft_id, Category.id_comp] at re
  rw [leftUnitAction_tensor, leftUnitAction_unit, re] at le
  have e : (tensorRightHomEquiv Y J Y (𝟙_ A)).symm (λ_ Y).inv = cap := by
    change (λ_ Y).inv ▷ J ≫ (α_ _ _ _).hom ≫ (𝟙_ A) ◁ cap ≫ (ρ_ _).hom = cap
    rw [← unitors_equal, leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have act : leftUnitAction z Y = 𝟙 Y := by
    apply (cancel_mono (λ_ Y).inv).mp
    apply (tensorRightHomEquiv Y J Y (𝟙_ A)).symm.injective
    rw [Category.id_comp, tensorRightHomEquiv_symm_naturality, e]
    exact le.symm
  refine ⟨⟨v.r ▷ Y, ?_, ?_⟩⟩
  · rw [← comp_whiskerRight, v.retract, id_whiskerRight]
  · rw [← comp_whiskerRight]
    simpa [leftUnitAction, z, Y] using congrArg (fun f => (λ_ Y).hom ≫ f ≫ (λ_ Y).inv) act

variable {u v} [Simple U]

def opposite (J : M) : Block v u :=
  ⟨J.objᘁ, dual_row v J.property.2, dual_column u J.property.1⟩

theorem oppositeSimple (J : M) [Simple J] : Simple (opposite J) := by
  let := simple_underlying u v J
  let : Simple (opposite J).obj := simple_rightDual ℂ J.obj
  exact simple v u _

attribute [local instance] oppositeSimple

def oppositeIso {J K : M} (e : J ≅ K) : opposite J ≅ opposite K :=
  (block v u).isoMk (dualIso ((P).ι.mapIso e)).symm

def oppositeOpposite (J : M) : opposite (opposite J) ≅ J :=
  (P).isoMk (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J.obj).some.symm

variable (u v)

def dualLabel (i : SimpleClass M) : SimpleClass (Block v u) :=
  SimpleClass.of (opposite i.rep)

theorem dualLabel_inv (i : SimpleClass M) : dualLabel v u (dualLabel u v i) = i :=
  (SimpleClass.of_eq_iff.mpr ⟨oppositeIso (SimpleClass.repOfIso (opposite i.rep)) ≪≫
    oppositeOpposite i.rep⟩).trans (SimpleClass.of_rep i)

/-- There is no choice of pivotal structure here. The double dual
is only used up to objectwise isomorphism. -/
def oppositeEquiv : SimpleClass M ≃ SimpleClass (Block v u) where
  toFun := dualLabel u v
  invFun := dualLabel v u
  left_inv := dualLabel_inv u v
  right_inv := dualLabel_inv v u

def oppositeEquiv_rep (i : SimpleClass M) : (oppositeEquiv u v i).rep ≅ opposite i.rep :=
  SimpleClass.repOfIso (opposite i.rep)

end CatLib.Frobenius.LocalBlock
