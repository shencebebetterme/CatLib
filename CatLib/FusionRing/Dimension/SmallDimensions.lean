/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.LinearAlgebra.KroneckerCosine
public import CatLib.FusionRing.Dimension.FusionFPDimension
public import CatLib.FusionRing.FusionSupport
public import Mathlib.Analysis.Matrix.PosDef

/-! # Small Perron roots and simple dimensions (EGNO 3.3.15–16) -/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Classical ComplexOrder NNReal ENNReal
namespace CatLib
variable {ι : Type*} [Fintype ι]

/-- The spectral radius of an integer matrix after extension to the complex numbers. -/
def matrixRadius (M : Matrix ι ι ℤ) : ℝ :=
  (spectralRadius ℂ (M.map (Int.castRingHom ℂ))).toReal

private theorem gram_maximum [Nonempty ι] (M : Matrix ι ι ℤ) :
    let G := M * Mᵀ
    let s := matrixRadius G
    Polynomial.aeval (s : ℂ) G.charpoly = 0 ∧
    ∀ z : ℂ, Polynomial.aeval z G.charpoly = 0 → ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧ z = (t : ℂ) := by
  let G := M * Mᵀ
  let A := M.map (Int.castRingHom ℂ)
  let Z := G.map (Int.castRingHom ℂ)
  have tr : Mᵀ.map (Int.castRingHom ℂ) = Aᴴ := by ext; simp [A]
  have gram : Z = A * Aᴴ := by simp only [Z, G, Matrix.map_mul, tr, A]
  have ps : Z.PosSemidef := gram ▸ posSemidef_self_mul_conjTranspose A
  let d := ps.isHermitian.eigenvalues
  obtain ⟨i, _, hi⟩ := exists_max_image univ d univ_nonempty
  have dp (j : ι) : 0 ≤ d j := ps.eigenvalues_nonneg j
  have spec (z : ℂ) : z ∈ spectrum ℂ Z ↔ ∃ j, (d j : ℂ) = z := by
    rw [ps.isHermitian.spectrum_eq_image_range]
    simp [Set.mem_image, d]
  let v : ℝ≥0 := ⟨d i, dp i⟩
  have rad : spectralRadius ℂ Z = (v : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · apply iSup_le
      intro z
      apply iSup_le
      intro hz
      obtain ⟨j, rfl⟩ := (spec z).mp hz
      apply ENNReal.coe_le_coe.mpr
      change ‖(d j : ℂ)‖ ≤ d i
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dp j)]
      exact hi j (mem_univ _)
    · have e : ‖(d i : ℂ)‖₊ = v := NNReal.eq (by change ‖(d i : ℂ)‖ = d i; simp [abs_of_nonneg (dp i)])
      rw [← e]
      exact le_iSup_of_le (d i : ℂ) (le_iSup_of_le ((spec _).mpr ⟨i, rfl⟩) le_rfl)
  have r : matrixRadius G = d i := by change (spectralRadius ℂ Z).toReal = _; rw [rad]; rfl
  change Polynomial.aeval (matrixRadius G : ℂ) G.charpoly = 0 ∧ _
  rw [r]
  refine ⟨(PositiveBasis.spectrum_integer_matrix G _).mp ((spec _).mpr ⟨i, rfl⟩), fun z hz => ?_⟩
  obtain ⟨j, rfl⟩ := (spec _).mp ((PositiveBasis.spectrum_integer_matrix G z).mpr hz)
  exact ⟨d j, dp j, hi j (mem_univ _), rfl⟩

/-- EGNO 3.3.15. An integer matrix whose radius below two equals its largest
singular value has radius `2 cos(π/n)`. The argument also works for signed entries. -/
theorem matrixRadius_eq_two_cos (M : Matrix ι ι ℤ)
    (gram : matrixRadius (M * Mᵀ) = matrixRadius M ^ 2) (small : matrixRadius M < 2) :
    ∃ n : ℕ, 2 ≤ n ∧ matrixRadius M = 2 * Real.cos (Real.pi / n) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    refine ⟨2, by decide, ?_⟩
    simp [matrixRadius, Real.cos_pi_div_two]
  | inr inhabited =>
    have nonneg : 0 ≤ matrixRadius M := ENNReal.toReal_nonneg
    obtain ⟨root, bound⟩ := gram_maximum M
    rw [gram] at root bound
    obtain ⟨n, hn, eq⟩ := kronecker_max_root _ (Matrix.charpoly_monic _) (sq_nonneg _) (by nlinarith) root bound
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have pos : 0 ≤ Real.cos (Real.pi / n) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.mpr (by positivity)).trans (by positivity))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn')
    exact ⟨n, hn, (sq_eq_sq₀ nonneg (by positivity)).mp eq⟩

namespace BasedRingData
variable {A : Type*} [Ring A] (B : BasedRingData ι A)

private theorem dual_matrix (i : ι) :
    (Algebra.leftMulMatrix B.basis (B.basis i))ᵀ =
    Algebra.leftMulMatrix B.basis (B.basis (B.dual i)) := by
  ext j k
  simp only [transpose_apply, Algebra.leftMulMatrix_eq_repr_mul]
  change B.coeff i j k = B.coeff (B.dual i) k j
  have e := B.repr_anti (B.basis (B.dual k) * B.basis i) (B.dual j)
  rw [map_mul, MulOpposite.unop_mul, B.anti_basis, B.anti_basis, B.dual_involutive k, B.dual_involutive j] at e
  exact (B.coeff_rotate i j k).trans e.symm

/-- EGNO 3.3.16. Every simple dimension strictly below two in a fusion ring
is `2 cos(π/n)` for an integer `n ≥ 3`. -/
theorem fpDim_eq_two_cos_of_lt_two (hu : B.IsUnital) (i : ι) (small : B.fpDim (B.basis i) < 2) :
    ∃ n : ℕ, 3 ≤ n ∧ B.fpDim (B.basis i) = 2 * Real.cos (Real.pi / n) := by
  let M := Algebra.leftMulMatrix B.basis (B.basis i)
  let ht := B.isTransitive_of_unital hu
  let f := B.fpDimRingHom hu ht
  have dim : B.fpDim (B.basis i) = matrixRadius M := by simp [PositiveBasis.fpDim, M, matrixRadius]
  have gram : matrixRadius (M * Mᵀ) = matrixRadius M ^ 2 := by
    rw [← dim, show Mᵀ = _ from B.dual_matrix i, ← map_mul]
    change (spectralRadius ℂ ((Algebra.leftMulMatrix B.basis (B.basis i * B.basis (B.dual i))).map (Int.castRingHom ℂ))).toReal = _
    rw [← B.fpDim_eq_spectralRadius_of_nonneg hu ht (fun k => B.mul_nonneg i (B.dual i) k)]
    change f (B.basis i * B.basis (B.dual i)) = _
    rw [map_mul]
    change B.fpDim (B.basis i) * B.fpDim (B.basis (B.dual i)) = _
    rw [B.fpDim_dual, sq]
  obtain ⟨n, hn, eq⟩ := matrixRadius_eq_two_cos M gram (dim ▸ small)
  refine ⟨n, ?_, dim.trans eq⟩
  by_contra! h
  have en : n = 2 := by omega
  have pos := B.fpDim_basis_pos hu ht i
  rw [dim, eq, en] at pos
  simp [Real.cos_pi_div_two] at pos

end BasedRingData
end CatLib
