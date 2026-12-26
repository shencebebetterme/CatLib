/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 22:49:54 +08:00
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Eigenvectors, spectra and scalar extension of integral matrices -/

@[expose] public section
open Matrix Polynomial
open scoped Classical

namespace CatLib
variable {I : Type*} [Fintype I]

/-- An eigenvalue in matrix form is exactly a point of the algebra spectrum. -/
theorem mem_spectrum_iff_mulVec_eigen {K : Type*} [Field K] [DecidableEq I]
    (A : Matrix I I K) (t : K) :
    t ∈ spectrum K A ↔ ∃ v : I → K, v ≠ 0 ∧ A *ᵥ v = t • v := by
  rw [← Matrix.spectrum_toLin' A, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
    exact ⟨v, hn, Module.End.mem_eigenspace_iff.mp hv⟩
  · rintro ⟨v, hn, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.mpr hv, hn⟩

/-- Scalar extension of an integer matrix has spectrum cut out by its integral
characteristic polynomial. -/
theorem PositiveBasis.spectrum_integer_matrix {K : Type*} [Field K] [DecidableEq I]
    (M : Matrix I I ℤ) (z : K) :
    z ∈ spectrum K (M.map (Int.castRingHom K)) ↔ Polynomial.aeval z M.charpoly = 0 := by
  rw [← Matrix.spectrum_toLin', Module.End.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', Matrix.charpoly_map]
  exact (Polynomial.eval_map_algebraMap M.charpoly z).congr_left

/-- Eigenvalues of integral matrices over arbitrary fields satisfy the
same monic integral equation. -/
theorem aeval_charpoly_of_mulVec {k : Type*} [Field k] [DecidableEq I] (M : Matrix I I ℤ)
    {d : I → k} {μ : k} (hd : d ≠ 0)
    (hμ : M.map (Int.castRingHom k) *ᵥ d = μ • d) :
    aeval μ M.charpoly = 0 :=
  (PositiveBasis.spectrum_integer_matrix M μ).mp
    ((mem_spectrum_iff_mulVec_eigen _ _).mpr ⟨d, hd, hμ⟩)

end CatLib
