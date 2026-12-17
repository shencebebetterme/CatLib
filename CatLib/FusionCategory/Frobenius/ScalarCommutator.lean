/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:56:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeMotion

/-! # Scalar commutators in prime dimension

Conjugates of a projectively central endomorphism have the same
eigenspaces up to permutation. The resulting finite orbit of a
proper subspace is impossible outside the finite-line case.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module RankOneUpdate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]

theorem scalar_projective_center (ρ : Representation ℂ G V) (irr : ρ.IsIrreducible)
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ)
    (A : End ℂ V) (h : ∀ k, ∃ z : ℂ, ρ k⁻¹ * A * ρ k = z • A) : Scalar A := by
  let := Module.nontrivial_of_finrank_pos prime.pos
  by_contra ns
  obtain ⟨a,ha⟩ := End.exists_eigenvalue A
  refine inf (Diagonal.orbit_of_subspace ρ irr prime _ ha (proper_eigen ns a) ?_)
  apply ((A.finite_hasEigenvalue).image (fun z => A.eigenspace z)).subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨z,hz⟩ := h k
  have nz : z ≠ 0 := by
    intro e
    apply ns
    refine ⟨0,?_⟩
    have t := congrArg (fun B => ρ k * B * ρ k⁻¹) hz
    simp only [e,zero_smul,mul_zero,zero_mul,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
      at t
    simpa only [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one,zero_smul] using t
  have eq : A.eigenspace (z*a) = (A.eigenspace a).map (ρ k) := by
    ext v
    constructor
    · intro hv
      refine ⟨ρ k⁻¹ v,End.mem_eigenspace_iff.mpr ?_,?_⟩
      · apply smul_right_injective _ nz
        change (z • A) (ρ k⁻¹ v) = _
        rw [← hz,End.mul_apply,← End.mul_apply (ρ k),← map_mul,mul_inv_cancel,map_one,
          End.one_apply,End.mul_apply,End.mem_eigenspace_iff.mp hv,map_smul,mul_smul]
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
    rintro ⟨u,hu,rfl⟩
    have e := congrArg (fun B : End ℂ V => ρ k * B) hz
    change ρ k * (ρ k⁻¹ * A * ρ k) = ρ k * (z • A) at e
    rw [← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul] at e
    rw [End.mem_eigenspace_iff,← End.mul_apply,e,End.mul_apply,LinearMap.smul_apply,
      End.mem_eigenspace_iff.mp hu,map_smul,map_smul,mul_smul]
  refine ⟨z*a,?_,eq⟩
  change A.eigenspace (z*a) ≠ ⊥
  rw [eq]
  intro zero
  apply ha
  have t := congrArg (Submodule.map (ρ k⁻¹)) zero
  rw [← Submodule.map_comp,← End.mul_eq_comp,← map_mul,inv_mul_cancel,map_one,
    Submodule.map_bot] at t
  exact (Submodule.map_id _).symm.trans t

theorem scalar_kernel_of_pure {Q : Type} [Group Q] [Finite Q]
    (ρ : Representation ℂ G V) (q : G →* Q) (f : G →* H)
    (irr : Representation.IsIrreducible (ρ.comp q.ker.subtype))
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ)
    (sc : ∀ g, q g = 1 → f g = 1 → Scalar (ρ g)) (g : G) (hg : f g = 1) :
    Scalar (ρ g) := by
  apply scalar_projective_center (ρ.comp q.ker.subtype) irr prime
    (fun h => inf (finite_line_of_kernel ρ q h))
  intro k
  have e : q k.val = 1 := k.property
  obtain ⟨z,hz⟩ := sc (k.val⁻¹*g*k.val*g⁻¹) (by simp [e]) (by simp [hg])
  refine ⟨z,?_⟩
  change ρ k.val⁻¹ * ρ g * ρ k.val = z • ρ g
  rw [← map_mul,← map_mul,← inv_mul_cancel_right (k.val⁻¹*g*k.val) g,map_mul,hz,smul_mul_assoc,one_mul]

end CatLib.Frobenius.External
