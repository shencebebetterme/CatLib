/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:26:06 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic

/-! # Equality in a weighted sum of phases -/

public section
namespace CatLib

/-- A positive weighted sum of phases equals its total weight only when
all phases are trivial, `∑ i, w i * z i = ∑ i, w i → ∀ i, z i = 1`. -/
theorem phases_eq_one_of_sum_eq_mass {I : Type*} [Fintype I] {w : I → ℝ} {z : I → ℂ}
    (pos : ∀ i, 0 < w i) (unit : ∀ i, ‖z i‖ = 1)
    (h : ∑ i, (w i : ℂ) * z i = ∑ i, (w i : ℂ)) (i : I) : z i = 1 := by
  have bound (j : I) (_ : j ∈ Finset.univ) : w j * (z j).re ≤ w j :=
    mul_le_of_le_one_right (pos j).le ((Complex.re_le_norm _).trans_eq (unit j))
  have re := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at re
  have maximal := (Finset.sum_eq_sum_iff_of_le bound).mp re i (Finset.mem_univ _)
  have eq := mul_left_cancel₀ (pos i).ne' (maximal.trans (mul_one (w i)).symm)
  have sq := Complex.norm_sub_one_sq_eq_of_norm_eq_one (unit i)
  rw [eq, sub_self, mul_zero] at sq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))

end CatLib
