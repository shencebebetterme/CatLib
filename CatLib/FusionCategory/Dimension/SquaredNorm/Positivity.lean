/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Eigenvalues of integer Gram matrices and sums of totally positive algebraic integers.
-/
public import CatLib.LinearAlgebra.IntegralGramSpectrum

@[expose] public section
/-!
# Positivity of squares of common eigenvalues

Let `N` be a square integer matrix and `v` a nonzero vector over a field `K` with
`N v = c v` and `Nᵀ v = c v`. Then `c ^ 2` is an eigenvalue of the Gram matrix `Nᵀ N`, hence a
root of its characteristic polynomial, a monic integer polynomial whose complex roots are
nonnegative real numbers (`SquaredNorm.aeval_sq_charpoly_eq_zero`,
`CatLib.exists_nonneg_of_aeval_gram`).

A finite nonempty sum of nonzero elements of a field of characteristic zero, each a root of a
monic integer polynomial whose complex roots are nonnegative real numbers, is not zero
(`SquaredNorm.sum_ne_zero_of_nonneg_roots`), and neither is a sum of inverses of such sums
(`SquaredNorm.sum_inv_sum_ne_zero_of_nonneg_roots`): an embedding into `ℂ` of the subfield they
generate sends each of them to a positive real number.
-/

open CatLib Matrix Polynomial

namespace SquaredNorm

/-- If `N v = c v` and `Nᵀ v = d v` for an integer matrix `N` and a nonzero vector `v` over a
field, then `d * c` is a root of the characteristic polynomial of `Nᵀ N`. -/
theorem aeval_mul_charpoly_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (N : Matrix I I ℤ) (v : I → K) (hv : v ≠ 0) (c d : K)
    (h1 : ∀ j, ∑ l, (N j l : K) * v l = c * v j)
    (h2 : ∀ l, ∑ j, (N j l : K) * v j = d * v l) :
    Polynomial.aeval (d * c) (N.transpose * N).charpoly = 0 := by
  set A : Matrix I I K := (N.transpose * N).map (Int.castRingHom K) with hA
  have hN1 : (N.map (Int.castRingHom K)).mulVec v = c • v := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    exact h1 j
  have hN2 : (N.transpose.map (Int.castRingHom K)).mulVec v = d • v := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply]
    exact h2 l
  have hAv : A.mulVec v = (d * c) • v := by
    rw [hA, Matrix.map_mul, ← Matrix.mulVec_mulVec, hN1, Matrix.mulVec_smul, hN2, smul_smul,
      mul_comm c d]
  exact aeval_charpoly_of_mulVec (N.transpose * N) hv hAv

/-- If `N v = c v` and `Nᵀ v = c v` for an integer matrix `N` and a nonzero vector `v` over a
field, then `c ^ 2` is a root of the characteristic polynomial of `Nᵀ N`. -/
theorem aeval_sq_charpoly_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (N : Matrix I I ℤ) (v : I → K) (hv : v ≠ 0) (c : K)
    (h1 : ∀ j, ∑ l, (N j l : K) * v l = c * v j)
    (h2 : ∀ l, ∑ j, (N j l : K) * v j = c * v l) :
    Polynomial.aeval (c ^ 2) (N.transpose * N).charpoly = 0 := by
  rw [sq]
  exact aeval_mul_charpoly_eq_zero N v hv c c h1 h2

/-- Finitely many nonzero elements of a field of characteristic zero, each of which is a root of
a monic integer polynomial whose complex roots are nonnegative real numbers, lie in a subfield
with an embedding into `ℂ` that takes each of them to a positive real number. -/
theorem exists_algHom_pos {K : Type*} [Field K] [CharZero K] {ι : Type*} (x : ι → K)
    (hx : ∀ i, x i ≠ 0)
    (hp : ∀ i, ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (x i) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r) :
    ∃ (F : IntermediateField ℚ K) (φ : F →ₐ[ℚ] ℂ) (y : ι → F) (r : ι → ℝ),
      (∀ i, (y i : K) = x i) ∧ (∀ i, 0 < r i) ∧ ∀ i, φ (y i) = r i := by
  have h : ∀ i, IsTotallyPositiveAlgebraic (x i) := fun i => by
    obtain ⟨P, hP, hroot, hz⟩ := hp i
    exact .of_nonneg_roots (hx i) hP hroot hz
  let φ : algebraicClosure ℚ K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  choose r hr he using fun i => (h i).choose_spec φ
  exact ⟨_, φ, fun i => ⟨_, (h i).choose⟩, r, fun _ => rfl, hr, he⟩

/-- A finite nonempty sum of nonzero elements of a field of characteristic zero, each of which
is a root of a monic integer polynomial whose complex roots are nonnegative real numbers, is not
zero. -/
theorem sum_ne_zero_of_nonneg_roots {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : ι → K) (hx : ∀ i, x i ≠ 0)
    (hp : ∀ i, ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (x i) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r) :
    ∑ i, x i ≠ 0 := by
  refine IsTotallyPositiveAlgebraic.ne_zero (.sum fun i => ?_)
  obtain ⟨P, hP, hroot, hz⟩ := hp i
  exact .of_nonneg_roots (hx i) hP hroot hz

/-- A finite nonempty sum of the inverses of finite nonempty sums of such elements is not
zero. -/
theorem sum_inv_sum_ne_zero_of_nonneg_roots {K : Type*} [Field K] [CharZero K] {ι : Type*}
    [Fintype ι] [Nonempty ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (x : ∀ i, κ i → K) (hx : ∀ i j, x i j ≠ 0)
    (hp : ∀ i j, ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (x i j) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r) :
    ∑ i, (∑ j, x i j)⁻¹ ≠ 0 := by
  refine IsTotallyPositiveAlgebraic.ne_zero (.sum_inv_sum fun i j => ?_)
  obtain ⟨P, hP, hroot, hz⟩ := hp i j
  exact .of_nonneg_roots (hx i j) hP hroot hz

end SquaredNorm
