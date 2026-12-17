/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumDimensions
public import CatLib.Models.Ising.ModularData

/-! # The level-two sine matrix (Example 3.3.22) -/

@[expose] public section
namespace CatLib

open CatLib

/-- At affine level two, `κ = 4`. Relabel highest weights `0,1,2` as the
EGNO Ising labels `𝟙,σ,ψ` (indices `0,2,1`). Twice the normalized BK sine
entry equals the corresponding entry of the unnormalized Ising S-matrix. -/
theorem slTwoS_level_two_eq_ising (a b : Fin 3) :
    ((2 * slTwoS 4 a b : ℝ) : ℂ) =
      Ising.S (Equiv.swap (1 : Fin 3) 2 a) (Equiv.swap (1 : Fin 3) 2 b) := by
  have root : Real.sqrt (2 / 4) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have sin3 : Real.sin (Real.pi * (3 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (3 / 4) = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  have sin6 : Real.sin (Real.pi * (3 / 2)) = -1 := by
    rw [show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have sin9 : Real.sin (Real.pi * (9 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (9 / 4) = Real.pi / 4 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_four]
  let table : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, Real.sqrt 2, 1; Real.sqrt 2, 0, -Real.sqrt 2; 1, -Real.sqrt 2, 1]
  have realEntry (i j : Fin 3) : 2 * slTwoS 4 i j = table i j := by
    rw [slTwoS, Nat.cast_ofNat, root]
    fin_cases i <;> fin_cases j <;> norm_num [table] <;> ring_nf <;>
      simp [sin3, sin6, sin9, ← div_eq_mul_inv, Real.sin_pi_div_two] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [realEntry]
  fin_cases a <;> fin_cases b <;> norm_num [table, Equiv.swap_apply_def, Ising.S, Ising.dimension_spin]

end CatLib
