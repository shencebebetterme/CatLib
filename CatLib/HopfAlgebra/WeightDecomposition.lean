/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:16:11 +08:00
-/
module

public import CatLib.HopfAlgebra.WeightArtinian
public import CatLib.HopfAlgebra.WeightIndependence

/-! # Block decomposition for a cocommutative coalgebra (EGNO Theorem 5.10.2)

For each vector, the finite quotient of the convolution algebra seen by
that vector has a nilpotent radical. The Chinese remainder theorem splits
the vector into components killed by powers of distinct maximal ideals.
-/

@[expose] public section
namespace CatLib

open Coradical WithConv Coalgebra
open scoped Classical
attribute [local instance] Coradical.regularModule Coradical.regularTower

private theorem split_torsion {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite ι] (J : ι → Ideal R) (hm : ∀ i, (J i).IsMaximal)
    (hi : Function.Injective J) (n : ℕ) :
    (⨆ i, Submodule.torsionBySet R M ↑(J i ^ n)) =
      Submodule.torsionBySet R M ↑(⨅ i, J i ^ n) := by
  let : Fintype ι := Fintype.ofFinite _
  have cop : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => J i ^ n ⊔ J j ^ n = ⊤) := by
    intro i _ j _ h
    have := hm i
    have := hm j
    exact Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_of_isMaximal (hi.ne h)).pow)
  simpa using Submodule.iSup_torsionBySet_ideal_eq_torsionBySet_iInf
    (M := M) (p := fun i => J i ^ n) (S := Finset.univ) cop

variable (k H : Type*) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  [IsCocomm k H] [IsAlgClosed k]

local notation "A" => WithConv (H →ₗ[k] k)

/-- Over an algebraically closed field every element of a cocommutative
coalgebra is a sum of generalized grouplike weight vectors. -/
theorem iSup_weightSpace_eq_top : (⨆ g : GroupLike k H, weightSpace g) = ⊤ := by
  classical
  apply top_unique
  intro x _
  let B := A ⧸ evaluationIdeal k x
  let q := Ideal.Quotient.mk (evaluationIdeal k x)
  let m : MaximalSpectrum B → Ideal A := fun p => p.asIdeal.comap q
  let : FiniteDimensional k B := finite_quotient k x
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hm (p : MaximalSpectrum B) : (m p).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective q hq
  obtain ⟨n, hn⟩ := exists_iInf_pow_le_evaluationIdeal k x
  let P : MaximalSpectrum B → Ideal A := fun p => m p ^ n
  have hi : Function.Injective m := fun _ _ he =>
    MaximalSpectrum.ext (Ideal.comap_injective_of_surjective q hq he)
  have hx : x ∈ ⨆ p, Submodule.torsionBySet A H ↑(P p) := by
    rw [split_torsion m hm hi n, Submodule.mem_torsionBySet_iff]
    exact fun a => smul_eq_zero_of_mem_evaluationIdeal x (hn a.property)
  have le : (⨆ p, Submodule.torsionBySet A H ↑(P p)).restrictScalars k ≤
      ⨆ g : GroupLike k H, weightSpace g := by
    rw [Submodule.restrictScalars_iSup]
    refine iSup_le fun p => ?_
    obtain ⟨g, hg⟩ := exists_weightIdeal_comap (k := k) x p
    refine le_iSup_of_le g ?_
    intro y hy
    change y ∈ Submodule.torsionBySet A H ↑(P p) at hy
    refine (mem_weightSpace_smul g y).mpr ⟨n, ?_⟩
    rw [← hg]
    exact fun a ha => (Submodule.mem_torsionBySet_iff _ _).mp hy ⟨a, ha⟩
  exact le hx

/-- The decomposition is an internal direct sum, without imposing finite
dimension or a characteristic restriction. -/
theorem weightSpace_isInternal :
    DirectSum.IsInternal (fun g : GroupLike k H => weightSpace g) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace k H) (iSup_weightSpace_eq_top k H)

end CatLib
