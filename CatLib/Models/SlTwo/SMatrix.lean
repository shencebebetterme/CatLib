/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:31:29 +08:00
-/

module

public import CatLib.Models.SlTwo.QuantumDimensions
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Affine sl₂ weights, Casimir twists and the two S-matrix normalizations -/

@[expose] public section
namespace CatLib.SlTwo

/-- The integrable weight alcove of `sl₂` at level `k` is `Weight k = {0, …, k}`. -/
abbrev Weight (k : ℕ) : Type := Fin (k + 1)
/-- The integrable alcove of `sl₂` at level `k` has `k + 1` weights. -/
theorem Weight_card (k : ℕ) : Fintype.card (Weight k) = k + 1 := Fintype.card_fin (k + 1)
/-- The Casimir ribbon twist of `sl₂` at level `k` is
`θ(j) = exp(πi · j(j + 2) / (2(k + 2)))`. -/
noncomputable def twist (k : ℕ) (j : Weight k) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((j.1 : ℂ) * ((j.1 : ℂ) + 2)) / (2 * ((k : ℂ) + 2)))
/-- Definitional unfolding of `twist`. -/
lemma twist_def (k : ℕ) (j : Weight k) : twist k j =
    Complex.exp (Real.pi * Complex.I * ((j.1 : ℂ) * ((j.1 : ℂ) + 2)) / (2 * ((k : ℂ) + 2))) := rfl
/-- The unitary Kac–Peterson `S`-matrix of `sl₂` at level `k` has entries
`Sᴷᴾ(j, ℓ) = √(2 / (k + 2)) · sin(π(j + 1)(ℓ + 1) / (k + 2))`. -/
noncomputable abbrev sineMatrix (k : ℕ) : Matrix (Weight k) (Weight k) ℝ :=
  fun j l => CatLib.slTwoS (k + 2) j l
/-- Definitional unfolding of `sineMatrix`. -/
lemma sineMatrix_def (k : ℕ) (j l : Weight k) : sineMatrix k j l =
    Real.sqrt (2 / ((k : ℝ) + 2)) *
      Real.sin (Real.pi * ((j.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / ((k : ℝ) + 2)) := by simp [CatLib.slTwoS]
/-- The normalized modular `S`-matrix of `sl₂` at level `k` has entries
`S(j, ℓ) = Sᴷᴾ(j, ℓ) / Sᴷᴾ(0, 0)`. -/
noncomputable def sMatrix (k : ℕ) (j l : Weight k) : ℝ :=
  sineMatrix k j l / sineMatrix k 0 0
/-- Definitional unfolding of `sMatrix`. -/
lemma sMatrix_def (k : ℕ) (j l : Weight k) :
    sMatrix k j l = sineMatrix k j l / sineMatrix k 0 0 := rfl
/-- The quantum dimension of weight `j` at level `k` is `d(j) = S(0, j)`. -/
noncomputable def qdim (k : ℕ) (j : Weight k) : ℝ := sMatrix k 0 j
/-- Definitional unfolding of `qdim`. -/
lemma qdim_def (k : ℕ) (j : Weight k) : qdim k j = sMatrix k 0 j := rfl
/-- The vacuum entry satisfies `Sᴷᴾ(0, 0) > 0` at every level `k`. -/
theorem sineMatrix_zero_zero_pos (k : ℕ) : 0 < sineMatrix k 0 0 := by
  rw [sineMatrix_def]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine mul_pos (Real.sqrt_pos.mpr (by positivity)) ?_
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
  rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
/-- The vacuum entry satisfies `Sᴷᴾ(0, 0) ≠ 0` at every level `k`. -/
theorem sineMatrix_zero_zero_ne_zero (k : ℕ) : sineMatrix k 0 0 ≠ 0 :=
  (sineMatrix_zero_zero_pos k).ne'
/-- The quantum dimension is the sine ratio
`d(j) = sin(π(j + 1) / (k + 2)) / sin(π / (k + 2))`. -/
theorem qdim_eq_div_sin (k : ℕ) (j : Weight k) :
    qdim k j =
      Real.sin (Real.pi * ((j.1 : ℝ) + 1) / ((k : ℝ) + 2)) /
        Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  rw [qdim_def, sMatrix_def, sineMatrix_def, sineMatrix_def]
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  exact mul_div_mul_left _ _ hsq
/-- Every weight `j` of `sl₂` at level `k` has positive quantum dimension `d(j) > 0`. -/
theorem qdim_pos (k : ℕ) (j : Weight k) : 0 < qdim k j := by
  rw [qdim_eq_div_sin]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hjm : (j.1 : ℝ) + 1 < (k : ℝ) + 2 := by exact_mod_cast (by omega : j.1 + 1 < k + 2)
  refine div_pos ?_ ?_
  · refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by positivity)) hm) ?_
    rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos]
  · refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
    rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
/-- The vacuum representation has quantum dimension `d(0) = 1`. -/
@[simp] theorem qdim_zero (k : ℕ) : qdim k 0 = 1 := by
  rw [qdim_def, sMatrix_def, div_self (sineMatrix_zero_zero_ne_zero k)]
/-- The unitary Kac–Peterson matrix is symmetric, `Sᴷᴾ(j, ℓ) = Sᴷᴾ(ℓ, j)`. -/
theorem sineMatrix_symm (k : ℕ) (j l : Weight k) :
    sineMatrix k j l = sineMatrix k l j := by simp only [sineMatrix_def]; congr 2; ring
/-- The normalized `S`-matrix is symmetric, `S(j, ℓ) = S(ℓ, j)`. -/
theorem sMatrix_symm (k : ℕ) (j l : Weight k) :
    sMatrix k j l = sMatrix k l j := by simp only [sMatrix_def, sineMatrix_symm]
/-- The vacuum row of the normalized `S`-matrix is `S(0, j) = d(j)`. -/
@[simp] theorem sMatrix_zero_left (k : ℕ) (j : Weight k) :
    sMatrix k 0 j = qdim k j := rfl
/-- The vacuum column of the normalized `S`-matrix is `S(j, 0) = d(j)`. -/
@[simp] theorem sMatrix_zero_right (k : ℕ) (j : Weight k) :
    sMatrix k j 0 = qdim k j := by rw [sMatrix_symm, sMatrix_zero_left]
/-- The vacuum ribbon twist is `θ(0) = 1`. -/
@[simp] theorem twist_zero (k : ℕ) : twist k 0 = 1 := by simp [twist_def]
/-- Every Casimir twist of `sl₂` lies on the unit circle, `‖θ(j)‖ = 1`. -/
@[simp] theorem norm_twist (k : ℕ) (j : Weight k) : ‖twist k j‖ = 1 := by
  rw [twist_def]
  have harg :
      Real.pi * Complex.I * ((j.1 : ℂ) * ((j.1 : ℂ) + 2)) / (2 * ((k : ℂ) + 2)) =
        (((Real.pi * ((j.1 : ℝ) * ((j.1 : ℝ) + 2)) / (2 * ((k : ℝ) + 2))) : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
  rw [harg]; exact Complex.norm_exp_ofReal_mul_I _

end CatLib.SlTwo
