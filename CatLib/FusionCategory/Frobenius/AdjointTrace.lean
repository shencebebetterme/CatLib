/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:25:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidDeterminant
public import CatLib.LinearAlgebra.ConjugationTrace
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # The adjoint trace criterion for the high-content blocks

The trace on End(V) forgets scalar factors. With the determinant
controlled, the lost scalar creates no obstruction to integrality.
No diagonalizability or complete reducibility assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open scoped Classical TensorProduct
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem integral_det_of_integral_spectrum (A : End ℂ V)
    (h : ∀ y, A.HasEigenvalue y → IsIntegral ℤ y) : IsIntegral ℤ (LinearMap.det A) := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IsIntegral.multiset_prod
  intro y hy
  exact h y ((End.hasEigenvalue_iff_isRoot_charpoly A y).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic A).ne_zero).mp hy))

theorem integral_of_paired_traces (A B : End ℂ V) (hBA : B * A = 1)
    (hd : IsIntegral ℤ (LinearMap.det A))
    (h : ∀ m : ℕ, 0 < m → IsIntegral ℤ
      (LinearMap.trace ℂ V (A^m) * LinearMap.trace ℂ V (B^m)))
    {x : ℂ} (hx : A.HasEigenvalue x) : IsIntegral ℤ x := by
  obtain ⟨v,hv,hn⟩ := hx.exists_hasEigenvector
  have he : A v = x • v := End.mem_eigenspace_iff.mp hv
  have hi : IsIntegral ℤ (LinearMap.det (x • B)) := by
    apply integral_det_of_integral_spectrum
    intro y hy
    obtain ⟨u,hu,hne⟩ := hy.exists_hasEigenvector
    have h₁ : x • B u = y • u := End.mem_eigenspace_iff.mp hu
    apply isIntegral_eigenvalue_of_integral_traces (TensorProduct.map A B)
    · intro m hm
      rw [TensorProduct.map_pow,LinearMap.trace_tensorProduct']
      exact h m hm
    · apply End.hasEigenvalue_of_hasEigenvector (x := v ⊗ₜ[ℂ] u)
      refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
      · rw [TensorProduct.map_tmul,he,TensorProduct.smul_tmul,h₁,TensorProduct.tmul_smul]
      · obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hne
        let T := (TensorProduct.rid ℂ V).toLinearMap.comp (φ.lTensor V)
        intro hz
        exact hn (by simpa [T,hφ] using congrArg T hz)
  have p := hi.mul hd
  rw [LinearMap.det_smul,mul_assoc,← map_mul,hBA,map_one,mul_one] at p
  exact IsIntegral.of_pow (finrank_pos_iff_exists_ne_zero.mpr ⟨v,hn⟩) p

variable {G : Type*} [Group G] (ρ : G →* End ℂ V)

/-- The linear automorphism of the block corresponding to a group element. -/
def blockEquiv (b : G) : V ≃ₗ[ℂ] V where
  __ := ρ b
  invFun := ρ b⁻¹
  left_inv v := by
    change (ρ b⁻¹ * ρ b) v = v
    rw [← map_mul,inv_mul_cancel,map_one,End.one_apply]
  right_inv v := by
    change (ρ b * ρ b⁻¹) v = v
    rw [← map_mul,mul_inv_cancel,map_one,End.one_apply]

theorem integral_of_conjugation (b : G) (hd : IsIntegral ℤ (LinearMap.det (ρ b)))
    (h : ∀ m : ℕ, 0 < m → IsIntegral ℤ
      (LinearMap.trace ℂ (End ℂ V) (blockEquiv ρ (b^m)).conj.toLinearMap)) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ b)) := by
  have ha (m : ℕ) (hm : 0 < m) := h m hm
  simp only [trace_conjugation] at ha
  have hi : ∀ x, (ρ b).HasEigenvalue x → IsIntegral ℤ x := by
    intro x hx
    refine integral_of_paired_traces (ρ b) (ρ b⁻¹) (by rw [← map_mul,inv_mul_cancel,map_one])
      hd ?_ hx
    intro m hm
    rw [← map_pow,← map_pow,inv_pow]
    exact ha m hm
  simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues (ρ b) hi 1

end CatLib.Frobenius
