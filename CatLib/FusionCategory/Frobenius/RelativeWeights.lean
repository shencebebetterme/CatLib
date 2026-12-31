/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:10:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricQuotient
public import CatLib.FusionCategory.Frobenius.ParabolicWeights
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Relative Frobenius weights on spaces of linear maps

The two actions need not be diagonalizable. A nonzero eigenmap carries
part of a generalized eigenspace to an ordinary eigenvector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


variable {A U V : Type} [Group A] [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  {σ : Representation ℂ A U} {ρ : Representation ℂ A V} {a : A}

theorem root_iff (T : End ℂ V) (z : ℂ) :
    z ∈ T.charpoly.roots ↔ T.HasEigenvalue z := by
  rw [Polynomial.mem_roots T.charpoly_monic.ne_zero,End.hasEigenvalue_iff_isRoot_charpoly]

theorem quotient_root {z : ℂ} (m : z ∈ (σ.linHom ρ a).charpoly.roots) :
    ∃ w ∈ (σ a).charpoly.roots, z * w ∈ (ρ a).charpoly.roots := by
  obtain ⟨T,hT⟩ := ((root_iff _ _).mp m).exists_hasEigenvector
  have e (u : U) : ρ a (T u) = z • T (σ a u) := by
    have eq := LinearMap.congr_fun hT.apply_eq_smul (σ a u)
    change ρ a (T (σ a⁻¹ (σ a u))) = z • T (σ a u) at eq
    rwa [σ.inv_self_apply] at eq
  by_contra! bad
  apply hT.2
  apply LinearMap.ker_eq_top.mp
  rw [← top_le_iff,← End.iSup_maxGenEigenspace_eq_top (σ a)]
  apply iSup_le
  intro w u hu
  obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace (σ a) _ _).mp hu
  by_cases h : w ∈ (σ a).charpoly.roots
  swap
  · by_cases b : u = 0
    · rw [b]; exact zero_mem _
    exact (h ((root_iff _ _).mpr (End.hasEigenvalue_of_hasGenEigenvalue
      (k := n) fun k => b (show u ∈ (⊥ : Submodule ℂ U) from
        k ▸ End.mem_genEigenspace_nat.mpr hn)))).elim
  have not := mt (root_iff _ _).mpr (bad w h)
  clear hu
  induction n generalizing u with
  | zero =>
    rw [pow_zero,End.one_apply] at hn
    rw [hn]
    exact zero_mem _
  | succ n ih =>
    rw [pow_succ,End.mul_apply] at hn
    have x := LinearMap.mem_ker.mp (ih hn)
    change T (σ a u - w • u) = 0 at x
    rw [map_sub,map_smul,sub_eq_zero] at x
    apply LinearMap.mem_ker.mpr
    by_contra ne
    exact not (eigenvalue_of_vector ⟨End.mem_eigenspace_iff.mpr
      (by rw [e,x,smul_smul]),ne⟩)

def Lower (ρ : Representation ℂ A V) (a : A) : Prop :=
  ∀ z ∈ (ρ a).charpoly.roots, 1 ≤ ‖z‖

def Upper (ρ : Representation ℂ A V) (a : A) : Prop :=
  ∀ z ∈ (ρ a).charpoly.roots, ‖z‖ ≤ 1

def Below (ρ : Representation ℂ A V) (a : A) : Prop :=
  ∀ z ∈ (ρ a).charpoly.roots, ‖z‖ < 1

theorem hom_upper (s : Lower σ a) (p : Upper ρ a) : Upper (σ.linHom ρ) a := by
  intro z hz
  obtain ⟨w,hw,t⟩ := quotient_root hz
  have u := p _ t
  rw [norm_mul] at u
  exact (le_mul_of_one_le_right (norm_nonneg _) (s _ hw)).trans u

theorem hom_below (s : Lower σ a) (p : Below ρ a) : Below (σ.linHom ρ) a := by
  intro z hz
  obtain ⟨w,hw,t⟩ := quotient_root hz
  have u := p _ t
  rw [norm_mul] at u
  exact (le_mul_of_one_le_right (norm_nonneg _) (s _ hw)).trans_lt u

theorem continuous_hom [TopologicalSpace A] [ContinuousInv A] {L : Type} [NormedField L]
    {κ : ℂ →+* L} (s : PlaceContinuous κ σ) (p : PlaceContinuous κ ρ) :
    PlaceContinuous κ (σ.linHom ρ) := by
  apply PlaceContinuous.operator
  intro T
  apply PlaceContinuous.operator
  intro u
  exact p.apply (((s.comp continuous_inv).map (LinearMap.applyₗ u)).map T)

end CatLib.Frobenius.External.Companion.Weights
