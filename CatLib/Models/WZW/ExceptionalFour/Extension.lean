/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:47:11 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Currents
public import CatLib.Models.WZW.ExceptionalFour.Charge
public import CatLib.FusionCategory.ModularHeight.UnitVacuum
public import CatLib.FusionCategory.Witt.ChargeRank

/-! # Every proper étale extension of G₂ at level four has vacuum norm two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
open ModularHeight Witt MonObj

theorem nontrivial_data (A : S) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (proper : ¬ Nonempty (A ≅ 𝟙_ S)) :
    Module.finrank ℂ (A ⟶ A) = 2 ∧
    fusionGlobalFPDim (C := S) ℂ = (2 * fusionFPDim ℂ A) ^ 2 := by
  let := SimpleClass.fintype ℂ S
  obtain ⟨fp,en⟩ := dimensions h
  have pos : multiplicity A extra ≠ 0 := by
    intro hz
    have := unit_isIso A h (by rw [en,hz]; decide)
    exact proper ⟨(asIso η[A]).symm⟩
  have ne : multiplicativeCentralCharge R ≠ 1 := by
    rw [S_charge,Ne,inv_eq_one]
    exact Ising.ζ_primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hi := two_le_local_globalFPDim_of_charge_ne_one (X := ambient) S_positive ne A h
  change 2 * fusionFPDim ℂ A ^ 2 ≤ fusionGlobalFPDim (C := S) ℂ at hi
  rw [S_globalFPDim] at hi
  have one : multiplicity A extra = 1 := by
    by_contra bad
    have hn : 2 ≤ (multiplicity A extra : ℝ) := by exact_mod_cast (show 2 ≤ multiplicity A extra by omega)
    have b : 1 + 2 * dim extra ≤ fusionFPDim ℂ A := by nlinarith [two_lt_extra]
    have c : (1 + 2 * dim extra) ^ 2 ≤ fusionFPDim ℂ A ^ 2 := by
      have := dim_pos extra
      gcongr
    nlinarith [two_lt_extra]
  rw [en,fp,one,S_globalFPDim]
  norm_num
  ring

end CatLib.WZW.ExceptionalFour
