/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:26:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitRatios
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Two eigenspaces with three independent dimension vectors each

The two rational action matrices need not commute. A common eigenvector
and the indicated Galois actions suffice.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open Finset Module
open scoped Classical
set_option maxHeartbeats 1200000
variable {J : Type*} [Fintype J] [Nonempty J]

private theorem three_in_space (v : J → ℂ) (nv : ∀ i, v i ≠ 0)
    (M N : J → J → ℚ) (z t : ℂ)
    (mz : ∀ i, ∑ j, (M i j : ℂ) * v j = z * v i)
    (nt : ∀ i, ∑ j, (N i j : ℂ) * v j = t * v i)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ^2) z ≠ z) (fix : σ t = t) :
    3 ≤ finrank ℂ (End.eigenspace (Matrix.of (fun i j => (N i j : ℂ))).mulVecLin t) := by
  let τ : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![1,σ,σ^2]
  let E := End.eigenspace (Matrix.of (fun i j => (N i j : ℂ))).mulVecLin t
  have mem (k : Fin 3) : (fun i => τ k (v i)) ∈ E := by
    have e : τ k t = t := by
      fin_cases k
      · rfl
      · exact fix
      change (σ^2) t = t
      rw [pow_two,AlgEquiv.mul_apply,fix,fix]
    apply End.mem_eigenspace_iff.mpr
    funext i
    change ∑ j, (N i j : ℂ) * τ k (v j) = t * τ k (v i)
    simpa only [map_sum,map_mul,map_ratCast,e] using congrArg (τ k) (nt i)
  let u : Fin 3 → E := fun k => ⟨_,mem k⟩
  have li : LinearIndependent ℂ u :=
    LinearIndependent.of_comp E.subtype (three_rat_conjugates v nv M z mz σ move)
  simpa only [Fintype.card_fin] using li.fintype_card_le_finrank

theorem six_of_two_actors (v : J → ℂ) (nv : ∀ i, v i ≠ 0)
    (M N : J → J → ℚ) (z t : ℂ)
    (mz : ∀ i, ∑ j, (M i j : ℂ) * v j = z * v i)
    (nt : ∀ i, ∑ j, (N i j : ℂ) * v j = t * v i)
    (σ ρ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ^2) z ≠ z) (fix : σ t = t) (other : ρ t ≠ t) :
    6 ≤ Fintype.card J := by
  let A := (Matrix.of (fun i j => (N i j : ℂ))).mulVecLin
  have one := three_in_space v nv M N z t mz nt σ move fix
  have inv (u : ℂ) : ρ⁻¹ (ρ u) = u := ρ.symm_apply_apply _
  have two : 3 ≤ finrank ℂ (End.eigenspace A (ρ t)) := by
    refine three_in_space (fun i => ρ (v i)) (fun i => (map_ne_zero ρ).mpr (nv i)) M N
      (ρ z) (ρ t) ?_ ?_ (ρ * σ * ρ⁻¹) ?_ ?_
    · intro i
      simpa only [map_sum,map_mul,map_ratCast] using congrArg ρ (mz i)
    · intro i
      simpa only [map_sum,map_mul,map_ratCast] using congrArg ρ (nt i)
    · rw [pow_two] at move ⊢
      simp only [AlgEquiv.mul_apply,inv]
      exact fun e => move (ρ.injective e)
    simp only [AlgEquiv.mul_apply,inv,fix]
  have bound := Submodule.finrank_add_finrank_le_of_disjoint
    ((End.eigenspaces_iSupIndep A).pairwiseDisjoint other)
  simpa using (Nat.add_le_add two one).trans bound

end CatLib.Frobenius.Tower
