/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:18:24 +08:00
-/
module

public import CatLib.Models.Ising.Symbols
public import CatLib.Models.TambaraYamagami.Cyclic
import Mathlib.Tactic.FinCases

/-! # The Tambara–Yamagami coefficients of the Ising associator

The Ising model orders the channels as unit, fermion and spin. Its three-spin
Hadamard coefficient supplies the duality scalar of the cyclic order-two family.
-/

@[expose] public section
namespace CatLib.Ising
open TambaraYamagami

/-- The channel labels of the Ising model in the order used by its associator. -/
def tambaraYamagamiLabels : Ising.Label ≃ TambaraYamagami.Label (ZMod 2) where
  toFun := ![.grp 0, .grp 1, .duality]
  invFun
    | .grp a => ![0, 1] a
    | .duality => 2
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem cyclicBicharacter_two_one : cyclicBicharacter 2 1 1 = -1 := by
  apply Units.ext
  change ((cyclicBicharacter 2 1 1 : ℂˣ) : ℂ) = -1
  rw [coe_cyclicBicharacter, show (1 : ZMod 2).val = 1 by decide]
  convert Complex.exp_pi_mul_I using 2
  norm_num
  ring

/-- The Ising Hadamard coefficient chooses the positive cyclic TY scalar. -/
theorem hadamard_eq_cyclicTau : hadamard = cyclicTau 2 1 := by
  have hfour : ζ ^ 4 = Complex.I := by
    rw [ζ, ← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have htwo : ζ ^ 2 = (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
    rw [ζ, ← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * (Real.pi / 8 * Complex.I) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rfl
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [hadamard, show (6 : ℕ) = 2 + 4 by decide, pow_add, hfour, htwo, cyclicTau_apply]
  push_cast
  field_simp [hn]
  linear_combination (1 - Complex.I ^ 2) * hs - 2 * Complex.I_sq

/-- The coefficient formula agrees on all six labels, including inadmissible paths. -/
theorem associator_eq_tambaraYamagami (a b c d x y : Ising.Label) :
    associator a b c d x y =
      TambaraYamagami.fSymbol (cyclicBicharacter 2) (cyclicTau 2 1)
        (tambaraYamagamiLabels a) (tambaraYamagamiLabels b) (tambaraYamagamiLabels c)
        (tambaraYamagamiLabels d) (tambaraYamagamiLabels x) (tambaraYamagamiLabels y) := by
  rw [← hadamard_eq_cyclicTau]
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases x <;> fin_cases y <;>
    first | rfl | norm_num [associator, Ising.fSymbol, Ising.fusion, value, tambaraYamagamiLabels,
      TambaraYamagami.fSymbol, TambaraYamagami.fusion, ζ_pow_eight, cyclicBicharacter_two_one,
      IsSymmetricBicharacter.map_zero_left (χ := cyclicBicharacter 2),
      IsSymmetricBicharacter.map_zero_right (χ := cyclicBicharacter 2)]
  all_goals decide

end CatLib.Ising
