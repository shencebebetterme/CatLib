/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionRing.PerronFrobenius.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
/-! # The Perron root as the largest nonnegative eigenvalue of an endomorphism -/

open Module Matrix

namespace PerronFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real number is an eigenvalue of an endomorphism `f` if and only if the matrix of `f` in a
finite basis has a nonzero eigenvector for it. -/
theorem hasEigenvalue_iff_exists_mulVec (e : Basis n ℝ V) (f : V →ₗ[ℝ] V) (μ : ℝ) :
    Module.End.HasEigenvalue f μ ↔
      ∃ z : n → ℝ, z ≠ 0 ∧ LinearMap.toMatrix e e f *ᵥ z = μ • z := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨e.equivFun v, fun h0 => hv.2 (e.equivFun.map_eq_zero_iff.1 h0), ?_⟩
    have h1 : f v = μ • v := hv.apply_eq_smul
    have h2 := LinearMap.toMatrix_mulVec_repr e e f v
    rw [h1] at h2
    funext i
    have h3 := congrFun h2 i
    simpa using h3
  · rintro ⟨z, hz, h⟩
    set v : V := e.equivFun.symm z with hv
    have hz' : e.equivFun v = z := e.equivFun.apply_symm_apply z
    have hrepr : (e.repr v : n → ℝ) = z := by
      rw [← Basis.equivFun_apply]
      exact hz'
    have hv0 : v ≠ 0 := fun h0 => hz (by rw [← hz', h0, map_zero])
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]
    apply e.equivFun.injective
    rw [map_smul, hz']
    have h2 := LinearMap.toMatrix_mulVec_repr e e f v
    rw [hrepr, h] at h2
    rw [Basis.equivFun_apply]
    exact h2.symm

/-- **Frobenius–Perron theorem for endomorphisms.**  If the matrix `M` of an endomorphism `f` of
a real vector space in a finite nonempty basis has entries `≥ 0`, then `perronRoot M` is the
greatest nonnegative eigenvalue of `f`. -/
theorem isGreatest_eigenvalues [Nonempty n] (e : Basis n ℝ V) (f : V →ₗ[ℝ] V)
    (hf : ∀ i j, 0 ≤ LinearMap.toMatrix e e f i j) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue f r}
      (perronRoot (LinearMap.toMatrix e e f)) := by
  refine ⟨⟨perronRoot_nonneg hf, ?_⟩, ?_⟩
  · rw [hasEigenvalue_iff_exists_mulVec e]
    obtain ⟨x, hx, hxeq⟩ := exists_eigenvector_mem_stdSimplex hf
    obtain ⟨j₀, hj₀⟩ := exists_pos_of_mem_stdSimplex hx
    exact ⟨x, Function.ne_iff.mpr ⟨j₀, hj₀.ne'⟩, hxeq⟩
  · rintro r ⟨-, hr⟩
    rw [hasEigenvalue_iff_exists_mulVec e] at hr
    obtain ⟨z, hz, hzeq⟩ := hr
    exact (le_abs_self r).trans (abs_le_perronRoot hf hz hzeq)

/-- The supremum of the nonnegative eigenvalues of an endomorphism whose matrix `M` in a finite
nonempty basis has entries `≥ 0` is `perronRoot M`. -/
theorem sSup_eigenvalues_eq_perronRoot [Nonempty n] (e : Basis n ℝ V) (f : V →ₗ[ℝ] V)
    (hf : ∀ i j, 0 ≤ LinearMap.toMatrix e e f i j) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue f r} = perronRoot (LinearMap.toMatrix e e f) :=
  (isGreatest_eigenvalues e f hf).csSup_eq

end PerronFrobenius
