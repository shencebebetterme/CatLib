/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Includes arguments adapted for CatLib from quantum-topology 4934c65.
-/
module

public import CatLib.LinearAlgebra.MatrixSpectrum
public import CatLib.NumberTheory.MinpolyRoots
public import Mathlib.Analysis.Matrix.PosDef

/-! # Rectangular integral Gram matrices and total positivity

Passing to a characteristic polynomial lets us work over an arbitrary
characteristic-zero field without assuming a complex embedding.
-/

@[expose] public section
namespace CatLib
open Matrix Polynomial
open scoped Classical ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The complex roots of the characteristic polynomial of a positive semidefinite matrix are
non-negative real numbers. -/
theorem exists_nonneg_of_eval_charpoly_posSemidef [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef) {z : ℂ}
    (hz : M.charpoly.eval z = 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have hroot : z ∈ M.charpoly.roots :=
    (mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hz
  rw [hM.isHermitian.roots_charpoly_eq_eigenvalues] at hroot
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hroot
  exact ⟨hM.isHermitian.eigenvalues i, hM.eigenvalues_nonneg i, hi.symm⟩

/-- The complex roots of the characteristic polynomial of a sum of integer matrices of the form
`L * Lᵀ` are non-negative real numbers. -/
theorem exists_nonneg_of_aeval_charpoly_sum_mul_transpose [DecidableEq n] {S : Type*} (s : Finset S)
    (L : S → Matrix n m ℤ) {z : ℂ}
    (hz : aeval z (∑ i ∈ s, L i * (L i)ᵀ).charpoly = 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have hmap : (∑ i ∈ s, L i * (L i)ᵀ).map (Int.castRingHom ℂ) =
      ∑ i ∈ s, (L i).map (Int.castRingHom ℂ) * ((L i).map (Int.castRingHom ℂ))ᴴ := by
    rw [← RingHom.mapMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_mul]
    congr 1
    ext j k
    simp
  have hpsd : ((∑ i ∈ s, L i * (L i)ᵀ).map (Int.castRingHom ℂ)).PosSemidef := by
    rw [hmap]
    exact posSemidef_sum s fun i _ => posSemidef_self_mul_conjTranspose _
  refine exists_nonneg_of_eval_charpoly_posSemidef hpsd ?_
  rw [Matrix.charpoly_map, eval_map, ← algebraMap_int_eq, ← aeval_def]
  exact hz

/-- Positive semidefiniteness of the complex Gram matrix controls all
conjugates of all its eigenvalues. -/
theorem exists_nonneg_of_aeval_gram [DecidableEq n] (M : Matrix m n ℤ) {z : ℂ}
    (hz : aeval z (Mᵀ * M).charpoly = 0) : ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) :=
  exists_nonneg_of_aeval_charpoly_sum_mul_transpose ({()} : Finset Unit)
    (fun _ => Mᵀ) (by simpa using hz)

variable {k : Type*} [Field k] [CharZero k] (N : Matrix m n ℤ) {d : n → k} {μ : k}

/-- Total positivity for all nonzero eigenvalues, including when the
map given by the rectangular matrix has a nontrivial kernel. -/
theorem integralGram_totallyPositive (hd : d ≠ 0) (hn : μ ≠ 0)
    (he : (Nᵀ * N).map (Int.castRingHom k) *ᵥ d = μ • d) :
    IsTotallyPositiveAlgebraic μ ∧ IsIntegral ℤ μ := by
  have root := aeval_charpoly_of_mulVec _ hd he
  exact ⟨.of_nonneg_roots hn (charpoly_monic _) root
    (fun _ => exists_nonneg_of_aeval_gram N), ⟨_, charpoly_monic _, root⟩⟩

/-- If the matrix is injective on complex vectors, no separate
nonvanishing assumption on the eigenvalue is necessary. -/
theorem integralGram_totallyPositive_of_injective
    (hN : Function.Injective (N.map (Int.castRingHom ℂ)).mulVec) (hd : d ≠ 0)
    (he : (Nᵀ * N).map (Int.castRingHom k) *ᵥ d = μ • d) :
    IsTotallyPositiveAlgebraic μ ∧ IsIntegral ℤ μ := by
  refine integralGram_totallyPositive N hd ?_ he
  rintro rfl
  rw [zero_smul] at he
  have sing := exists_mulVec_eq_zero_iff.mp ⟨d, hd, he⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, Int.cast_eq_zero] at sing
  have zero : ((Nᵀ * N).map (Int.castRingHom ℂ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, sing, map_zero]
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr zero
  have tr : Nᵀ.map (Int.castRingHom ℂ) = (N.map (Int.castRingHom ℂ))ᴴ := by ext; simp
  rw [Matrix.map_mul, tr, conjTranspose_mul_self_mulVec_eq_zero] at hv0
  exact hv (hN (hv0.trans (mulVec_zero _).symm))

end CatLib
