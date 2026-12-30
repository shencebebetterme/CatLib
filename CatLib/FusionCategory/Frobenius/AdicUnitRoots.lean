/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:55:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticCoefficients
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Adic sizes of Frobenius roots on the test curves

Compact monodromy bounds the powers of any eigenvalue and of its
inverse. This applies to reducible systems as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module

variable {H V K : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [NormedField K] {κ : ℂ →+* K} {ρ : Representation ℂ H V}

/-- All eigenvalues have norm one at the specified place. -/
def UnitsAt (κ : ℂ →+* K) (ρ : Representation ℂ H V) (g : H) : Prop :=
  ∀ z ∈ (ρ g).charpoly.roots, ‖κ z‖ = 1

private theorem eigen_bound (h : PlaceBounded κ ρ) {g : H} {z : ℂ} {v : V}
    (e : End.HasEigenvector (ρ g) z v) : ‖κ z‖ ≤ 1 := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ e.2
  obtain ⟨M,b⟩ := h (f.comp (LinearMap.applyₗ v))
  by_contra! lt
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt M lt
  have u : ‖κ (f (ρ (g^n) v))‖ ≤ M := b _
  rw [map_pow ρ,e.pow_apply,map_smul,hf,smul_eq_mul,mul_one,map_pow,norm_pow] at u
  exact l.not_ge u

theorem PlaceBounded.unitsAt (h : PlaceBounded κ ρ) (g : H) : UnitsAt κ ρ g := by
  intro z hz
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have e : z • ρ g⁻¹ v = v := by
    rw [← map_smul,← hv.apply_eq_smul,Representation.inv_self_apply]
  have nz : z ≠ 0 := fun eq => hv.2 (by rw [eq,zero_smul] at e; exact e.symm)
  have ev : End.HasEigenvector (ρ g⁻¹) z⁻¹ v := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_,hv.2⟩
    exact (inv_smul_eq_iff₀ nz).mpr e.symm |>.symm
  have b := eigen_bound h ev
  rw [map_inv₀,norm_inv,inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero κ).mpr nz))] at b
  exact le_antisymm (eigen_bound h hv) b

theorem PlaceContinuous.unitsAt [TopologicalSpace H] [CompactSpace H]
    (h : PlaceContinuous κ ρ) (g : H) : UnitsAt κ ρ g := h.bounded.unitsAt g

end CatLib.Frobenius.External.Companion
