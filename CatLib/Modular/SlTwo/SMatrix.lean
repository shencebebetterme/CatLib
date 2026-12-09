/-
Adapted from PaperLib at e40841e3, under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import CatLib.Modular.SlTwo.QuantumDimensions
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Affine sl₂ weights, Casimir twists and the two S-matrix normalizations -/

@[expose] public section
namespace CatLib.SlTwo

/-- The level-$k$ integrable weight alcove $P_+^k(\mathfrak{sl}_2) = \{0, \dots, k\}$. -/
abbrev Weight (k : ℕ) : Type := Fin (k + 1)
/-- Cardinality of the level-$k$ integrable alcove for $\mathfrak{sl}_2$. -/
theorem Weight_card (k : ℕ) : Fintype.card (Weight k) = k + 1 := Fintype.card_fin (k + 1)
/-- Casimir ribbon twist $\theta_j = \exp(\pi i j(j+2) / (2(k+2)))$ for $\mathfrak{sl}_2$ at
level $k$. -/
noncomputable def twist (k : ℕ) (j : Weight k) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((j.1 : ℂ) * ((j.1 : ℂ) + 2)) / (2 * ((k : ℂ) + 2)))
/-- Definitional unfolding of `twist`. -/
lemma twist_def (k : ℕ) (j : Weight k) : twist k j =
    Complex.exp (Real.pi * Complex.I * ((j.1 : ℂ) * ((j.1 : ℂ) + 2)) / (2 * ((k : ℂ) + 2))) := rfl
/-- Unitary Kac--Peterson $S$-matrix $S^{\mathrm{KP}}_{j, \ell} = \sqrt{2 / (k + 2)}
\sin(\pi (j + 1)(\ell + 1) / (k + 2))$ for $\mathfrak{sl}_2$ at level $k$. -/
noncomputable abbrev sineMatrix (k : ℕ) : Matrix (Weight k) (Weight k) ℝ :=
  fun j l => CatLib.slTwoS (k + 2) j l
/-- Definitional unfolding of `sineMatrix`. -/
lemma sineMatrix_def (k : ℕ) (j l : Weight k) : sineMatrix k j l =
    Real.sqrt (2 / ((k : ℝ) + 2)) *
      Real.sin (Real.pi * ((j.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / ((k : ℝ) + 2)) := by simp [CatLib.slTwoS]
/-- Normalized modular $S$-matrix $S_{j, \ell} = S^{\mathrm{KP}}_{j, \ell} / S^{\mathrm{KP}}_{0, 0}$
for $\mathfrak{sl}_2$ at level $k$. -/
noncomputable def sMatrix (k : ℕ) (j l : Weight k) : ℝ :=
  sineMatrix k j l / sineMatrix k 0 0
/-- Definitional unfolding of `sMatrix`. -/
lemma sMatrix_def (k : ℕ) (j l : Weight k) :
    sMatrix k j l = sineMatrix k j l / sineMatrix k 0 0 := rfl
/-- Quantum dimension $d_j = S_{0, j}$ for $\mathfrak{sl}_2$ at level $k$. -/
noncomputable def qdim (k : ℕ) (j : Weight k) : ℝ := sMatrix k 0 j
/-- Definitional unfolding of `qdim`. -/
lemma qdim_def (k : ℕ) (j : Weight k) : qdim k j = sMatrix k 0 j := rfl
/-- Positivity of $S^{\mathrm{KP}}_{0, 0}$ for $\mathfrak{sl}_2$ at every level $k$. -/
theorem sineMatrix_zero_zero_pos (k : ℕ) : 0 < sineMatrix k 0 0 := by
  rw [sineMatrix_def]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine mul_pos (Real.sqrt_pos.mpr (by positivity)) ?_
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
  rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
/-- Nonvanishing of $S^{\mathrm{KP}}_{0, 0}$ for $\mathfrak{sl}_2$ at every level $k$. -/
theorem sineMatrix_zero_zero_ne_zero (k : ℕ) : sineMatrix k 0 0 ≠ 0 :=
  (sineMatrix_zero_zero_pos k).ne'
/-- Explicit sine-ratio formula for the quantum dimension $d_j$ of $\mathfrak{sl}_2$. -/
theorem qdim_eq_div_sin (k : ℕ) (j : Weight k) :
    qdim k j =
      Real.sin (Real.pi * ((j.1 : ℝ) + 1) / ((k : ℝ) + 2)) /
        Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  rw [qdim_def, sMatrix_def, sineMatrix_def, sineMatrix_def]
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  exact mul_div_mul_left _ _ hsq
/-- Positivity of every quantum dimension $d_j$ for $\mathfrak{sl}_2$ at level $k$. -/
theorem qdim_pos (k : ℕ) (j : Weight k) : 0 < qdim k j := by
  rw [qdim_eq_div_sin]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hjm : (j.1 : ℝ) + 1 < (k : ℝ) + 2 := by exact_mod_cast (by omega : j.1 + 1 < k + 2)
  refine div_pos ?_ ?_
  · refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by positivity)) hm) ?_
    rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos]
  · refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
    rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
/-- The vacuum representation has quantum dimension $1$. -/
@[simp] theorem qdim_zero (k : ℕ) : qdim k 0 = 1 := by
  rw [qdim_def, sMatrix_def, div_self (sineMatrix_zero_zero_ne_zero k)]
/-- Symmetry of the unitary Kac--Peterson $S$-matrix for $\mathfrak{sl}_2$. -/
theorem sineMatrix_symm (k : ℕ) (j l : Weight k) :
    sineMatrix k j l = sineMatrix k l j := by simp only [sineMatrix_def]; congr 2; ring
/-- Symmetry of the normalized $S$-matrix for $\mathfrak{sl}_2$. -/
theorem sMatrix_symm (k : ℕ) (j l : Weight k) :
    sMatrix k j l = sMatrix k l j := by simp only [sMatrix_def, sineMatrix_symm]
/-- Vacuum row of the normalized $\mathfrak{sl}_2$ $S$-matrix. -/
@[simp] theorem sMatrix_zero_left (k : ℕ) (j : Weight k) :
    sMatrix k 0 j = qdim k j := rfl
/-- Vacuum column of the normalized $\mathfrak{sl}_2$ $S$-matrix. -/
@[simp] theorem sMatrix_zero_right (k : ℕ) (j : Weight k) :
    sMatrix k j 0 = qdim k j := by rw [sMatrix_symm, sMatrix_zero_left]
/-- The vacuum ribbon twist equals $1$. -/
@[simp] theorem twist_zero (k : ℕ) : twist k 0 = 1 := by simp [twist_def]
/-- Every $\mathfrak{sl}_2$ Casimir twist lies on the unit circle. -/
@[simp] theorem norm_twist (k : ℕ) (j : Weight k) : ‖twist k j‖ = 1 := by
  rw [twist_def]
  have harg :
      Real.pi * Complex.I * ((j.1 : ℂ) * ((j.1 : ℂ) + 2)) / (2 * ((k : ℂ) + 2)) =
        (((Real.pi * ((j.1 : ℝ) * ((j.1 : ℝ) + 2)) / (2 * ((k : ℝ) + 2))) : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
  rw [harg]; exact Complex.norm_exp_ofReal_mul_I _

end CatLib.SlTwo
