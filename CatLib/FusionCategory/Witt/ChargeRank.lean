/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:37:39 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Pointed.Rank

/-! # A dimension bound for condensation at nontrivial central charge

The central charge of a positive ribbon survives condensation. A nontrivial
phase forces at least two simple classes both before and after condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}

theorem two_le_globalFPDim_of_charge_ne_one (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r ≠ 1) :
    2 ≤ fusionGlobalFPDim (C := X.C) ℂ := by
  have nt : Nontrivial (SimpleClass X.C) := by
    by_contra! ht
    have d := (fusionGlobalFPDim_eq_one_iff_unitClass (C := X.C) ℂ).mpr
      (fun i => Subsingleton.elim i _)
    exact h (charge_eq_one_of_class_zero
      (zero_of_units X ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits ℂ).mp d)) hr)
  apply le_trans _ (rank_le_globalFPDim (C := X.C) ℂ)
  exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr nt

theorem two_le_local_globalFPDim_of_charge_ne_one (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r ≠ 1) (A : X.C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject ℂ A) :
    2 * fusionFPDim ℂ A ^ 2 ≤ fusionGlobalFPDim (C := X.C) ℂ := by
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  let := SimpleClass.fintype ℂ (LocalModules A)
  have e : 2 ≤ fusionGlobalFPDim (C := LocalModules A) ℂ :=
    two_le_globalFPDim_of_charge_ne_one (X := X.condense A ha)
      (LocalModules.positiveRibbon A ha hr) ((charge_local (X := X) A ha hr).trans_ne h)
  rw [LocalModules.globalFPDim ℂ A ha X.nd] at e
  exact (le_div_iff₀ (pow_pos (LocalModules.fpDim_pos_of_connectedEtale ℂ ha) 2)).mp e

end CatLib.Witt
