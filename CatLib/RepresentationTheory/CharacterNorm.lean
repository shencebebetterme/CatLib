/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:01:34 +08:00
-/
module

public import CatLib.RepresentationTheory.HaarProjection
public import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The character norm criterion for irreducibility -/

@[expose] public section

namespace CatLib.RepresentationTheory

open Module MeasureTheory MeasureTheory.Measure
open scoped MonoidAlgebra

/-- A semisimple representation of a monoid is irreducible exactly when
its endomorphism algebra is one-dimensional over the algebraically closed base
field. Every submodule projection must then be scalar. -/
theorem irreducible_iff_finrank_intertwining_eq_one
    {k G V : Type*} [Field k] [IsAlgClosed k] [Monoid G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] :
    ρ.IsIrreducible ↔ finrank k (Representation.IntertwiningMap ρ ρ) = 1 := by
  constructor
  · intro h
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · intro hd
    have hnV : Nontrivial V := by
      by_contra hn
      have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
      have : Subsingleton (Representation.IntertwiningMap ρ ρ) :=
        ⟨fun f g ↦ Representation.IntertwiningMap.ext (Subsingleton.elim _ _)⟩
      simp [Module.finrank_eq_zero_of_subsingleton] at hd
    have hs := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      inferInstance
    rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
    have hn : Nontrivial ρ.asModule := (ρ.asModuleEquiv).nontrivial
    have he : finrank k (Module.End k[G] ρ.asModule) = 1 :=
      (Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finrank_eq.symm.trans hd
    apply IsSimpleOrder.of_forall_eq_top
    intro U hU
    obtain ⟨W, hW⟩ := exists_isCompl U
    let P := U.projection W hW
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one he
      (one_ne_zero : (1 : Module.End k[G] ρ.asModule) ≠ 0) P
    have hcn : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      obtain ⟨u, hu, hnu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      exact hnu ((U.projection_apply_of_mem_left hW hu).symm.trans (LinearMap.congr_fun hc.symm u))
    apply top_unique
    intro x _
    have hx := U.projection_apply_mem hW x
    change P x ∈ U at hx
    rw [← hc] at hx
    change c • x ∈ U at hx
    have hx' : c⁻¹ • (c • x) ∈ U := (U.restrictScalars k).smul_mem c⁻¹ hx
    simpa [smul_smul, hcn] using hx'

/-- The Haar squared character norm of a finite-dimensional semisimple
representation is one exactly for irreducible representations. -/
theorem irreducible_iff_integral_character_norm_eq_one
    {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : ContinuousCoefficients ρ)
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] [ρ.IsSemisimpleRepresentation] :
    ρ.IsIrreducible ↔ (∫ g, ρ.character g * ρ.character g⁻¹ ∂μ) = 1 := by
  rw [integral_character_mul_character_inv ρ hρ μ ρ hρ, irreducible_iff_finrank_intertwining_eq_one ρ]
  exact_mod_cast Iff.rfl

open scoped DirectSum Classical

/-- The character of a finite direct sum is the sum of the constituent characters. -/
theorem character_directSum {k G ι : Type*} [Field k] [Monoid G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (σ : (i : ι) → Representation k G (V i)) (g : G) :
    (Representation.directSum σ).character g = ∑ i, (σ i).character g := by
  classical
  let P (i : ι) := DirectSum.component k ι V i
  let J (i : ι) := DirectSum.lof k ι V i
  have eq : (Representation.directSum σ) g = ∑ i, J i ∘ₗ (σ i g ∘ₗ P i) := by
    ext i v j
    simp [P, J, Representation.directSum_apply, DirectSum.component, DirectSum.lof]
    rw [Finset.sum_eq_single j (fun a _ ha ↦ DFinsupp.single_eq_of_ne ha.symm)
      (by simp)]
    change (σ j g) ((DFinsupp.single i v : Π₀ a, V a) j) =
      (DFinsupp.single j ((σ j g) ((DFinsupp.single i v : Π₀ a, V a) j)) : Π₀ a, V a) j
    rw [DFinsupp.single_eq_same]
  rw [Representation.character, eq, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm' _ (J i)]
  congr 1
  ext v
  change (σ i g) ((DFinsupp.single i v : Π₀ a, V a) i) = _
  rw [DFinsupp.single_eq_same]

private theorem continuous_character {G X : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (τ : Representation ℂ G X) (ht : ContinuousCoefficients τ) : Continuous τ.character := by
  let b := finBasis ℂ X
  change Continuous (fun g ↦ LinearMap.trace ℂ X (τ g))
  simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  exact continuous_finsetSum _ fun i _ ↦ by simpa only [Basis.coord_apply] using ht (b.coord i) (b i)

/-- The character pairing with an irreducible counts exactly the isomorphic
summands in any given finite irreducible decomposition, with repetitions. -/
theorem integral_character_directSum_multiplicity {G V ι : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hρ : ContinuousCoefficients ρ)
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)] (σ : (i : ι) → Representation ℂ G (W i))
    [∀ i, (σ i).IsIrreducible] (hσ : ∀ i, ContinuousCoefficients (σ i))
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] :
    (∫ g, (Representation.directSum σ).character g * ρ.character g⁻¹ ∂μ) =
      ∑ i, (if Nonempty (Representation.Equiv ρ (σ i)) then (1 : ℂ) else 0) := by
  classical
  simp_rw [character_directSum, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [fun i ↦ haar_character_orthogonality ρ hρ μ (σ i) (hσ i)]
  · intro i _
    exact ((continuous_character _ (hσ i)).mul ((continuous_character _ hρ).comp continuous_inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end CatLib.RepresentationTheory
