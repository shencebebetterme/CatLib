/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.RegularCharacter
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.Minpoly.Field

/-! # Algebraic integrality and the conjugate bound for FP dimensions -/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Classical
namespace CatLib.PositiveBasis
variable {ι A : Type*} [Ring A] [Fintype ι] (B : PositiveBasis ι A)

/-- Scalar extension of an integer matrix has spectrum cut out by its integral
characteristic polynomial. -/
theorem spectrum_integer_matrix {K : Type*} [Field K] [CharZero K]
    (M : Matrix ι ι ℤ) (z : K) :
    z ∈ spectrum K (M.map (Int.castRingHom K)) ↔ Polynomial.aeval z M.charpoly = 0 := by
  rw [← Matrix.spectrum_toLin', Module.End.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', Matrix.charpoly_map]
  exact (Polynomial.eval_map_algebraMap M.charpoly z).congr_left

private theorem regular_matrix_eigen (hu : B.IsUnital) (h : B.IsTransitive) (a : A) :
    let R := (Algebra.leftMulMatrix B.basis a).map (Int.castRingHom ℝ)
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, 0 < v i) ∧ R *ᵥ v = B.fpDim a • v := by
  obtain ⟨v, pos, reg, _⟩ := B.exists_unique_complex_regular hu h
  refine ⟨v, reg.1, pos, funext fun j => ?_⟩
  simpa [mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul] using (reg.2 a j).1

private theorem fpDim_aeval_charpoly (hu : B.IsUnital) (h : B.IsTransitive) (a : A) :
    Polynomial.aeval (B.fpDim a) (Algebra.leftMulMatrix B.basis a).charpoly = 0 := by
  obtain ⟨v, hn, _, he⟩ := B.regular_matrix_eigen hu h a
  apply (spectrum_integer_matrix _ _).mp
  exact (mem_spectrum_iff_mulVec_eigen _ _).mpr ⟨v, hn, he⟩

/-- EGNO 3.3.5. Every virtual element has algebraic integer FP dimension. -/
theorem fpDim_integral (hu : B.IsUnital) (h : B.IsTransitive) (a : A) :
    _root_.IsIntegral ℤ (B.fpDim a) :=
  ⟨_, Matrix.charpoly_monic _, B.fpDim_aeval_charpoly hu h a⟩

/-- The FP dimension of a positive element bounds every conjugate in modulus. -/
theorem fpDim_conjugate_bound (hu : B.IsUnital) (h : B.IsTransitive)
    (a : A) (ha : ∀ i, 0 ≤ B.basis.repr a i) (z : ℂ)
    (hz : Polynomial.aeval z (minpoly ℚ (B.fpDim a)) = 0) : ‖z‖ ≤ B.fpDim a := by
  classical
  let r := B.fpDim a
  let M := Algebra.leftMulMatrix B.basis a
  let R := M.map (Int.castRingHom ℝ)
  let Z := M.map (Int.castRingHom ℂ)
  obtain ⟨v, _, pos, he⟩ := B.regular_matrix_eigen hu h a
  have hp : Polynomial.aeval r M.charpoly = 0 := B.fpDim_aeval_charpoly hu h a
  have castR : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := Subsingleton.elim _ _
  have castC : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := Subsingleton.elim _ _
  have div : minpoly ℚ r ∣ M.charpoly.map (Int.castRingHom ℚ) := by
    apply minpoly.dvd
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map, castR] using hp
  obtain ⟨g, hg⟩ := div
  have root : Polynomial.aeval z (M.charpoly.map (Int.castRingHom ℚ)) = 0 := by rw [hg, map_mul, hz, zero_mul]
  have mem := (spectrum_integer_matrix M z).mpr (by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map, castC] using root)
  obtain ⟨w, hw, eq⟩ := (mem_spectrum_iff_mulVec_eigen Z z).mp mem
  have cm : R.map Complex.ofReal = Z := by ext; simp [R, Z]
  apply norm_eigenvalue_le_of_positive_eigenvector R _ pos he hw (cm.symm ▸ eq)
  intro j b
  change 0 ≤ ((M j b : ℤ) : ℝ)
  rw [show M j b = _ from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _]
  norm_cast
  change 0 ≤ B.basis.coord j (a * B.basis b)
  rw [← B.basis.sum_repr a, Finset.sum_mul]
  simp only [smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  exact sum_nonneg fun t _ => _root_.mul_nonneg (ha t) (B.mul_nonneg t b j)

/-- EGNO 3.3.4. Every simple dimension is an algebraic integer at least one, and
its absolute value bounds the modulus of each of its algebraic conjugates. -/
theorem fpDim_basis_integral_conjugates (hu : B.IsUnital) (h : B.IsTransitive) (i : ι) :
    let r := B.fpDim (B.basis i)
    _root_.IsIntegral ℤ r ∧ 1 ≤ r ∧ ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ r) = 0 → ‖z‖ ≤ r := by
  classical
  let r := B.fpDim (B.basis i)
  obtain ⟨v, pos, reg, _⟩ := B.exists_unique_complex_regular hu h
  obtain ⟨u, hu⟩ := hu
  let : Nonempty ι := ⟨u⟩
  refine ⟨B.fpDim_integral ⟨u, hu⟩ h _, ?_,
    B.fpDim_conjugate_bound ⟨u, hu⟩ h _ (fun j => by
      rw [Module.Basis.repr_self]; by_cases e : i = j <;> simp [e])⟩
  obtain ⟨j, _, hj⟩ := exists_min_image univ v univ_nonempty
  obtain ⟨l, hl⟩ := (h i j).1
  have hcoef : 1 ≤ B.coeff i l j := by have := B.mul_nonneg i l j; change 0 ≤ B.coeff i l j at this; omega
  have hn (b : ι) : 0 ≤ (B.coeff i b j : ℝ) * v b := _root_.mul_nonneg
    (by exact_mod_cast B.mul_nonneg i b j) (pos b).le
  have low : v j ≤ r * v j := calc
    v j ≤ v l := hj l (mem_univ _)
    _ ≤ (B.coeff i l j : ℝ) * v l := le_mul_of_one_le_left (pos l).le (by exact_mod_cast hcoef)
    _ ≤ ∑ b, (B.coeff i b j : ℝ) * v b := single_le_sum (fun b _ => hn b) (mem_univ l)
    _ = r * v j := (reg.2 (B.basis i) j).1
  exact (le_of_mul_le_mul_right (by simpa using low : 1 * v j ≤ r * v j) (pos j))

end CatLib.PositiveBasis
