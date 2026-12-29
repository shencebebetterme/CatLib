/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:54:21 +08:00
-/
module

public import CatLib.Classification.RankFive.Entry
public import CatLib.Classification.RankFive.DimensionField
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.FusionCategory.Grothendieck.GaloisTables
public import CatLib.Classification.RankFive.InvolutionClassification
public import CatLib.Classification.RankFive.Integral.General
public import CatLib.Classification.RankFive.FourInvertibles
public import CatLib.Classification.RankFive.Cubic
public import CatLib.Classification.RankFive.PerfectQuintic
public import CatLib.Classification.RankFive.PerfectQuadratic
public import CatLib.Classification.RankFive.StrictWeak
public import CatLib.Classification.RankFive.Sphericality
public import CatLib.Classification.RankFive.PerfectQuartic
public import CatLib.FusionCategory.Grothendieck.RuleBounds
public import CatLib.Models.RankFive.Dimension

/-!
# The seventeen fusion rules of rank five

The scalar conjugate furnished by spherical descent has the same
multiplication on simple classes. For its positive pivot, the nonintegral
cases split by the number of invertibles. The case of a single invertible
splits further by the degree of the global dimension.

See S. Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
hexagon:2611.00986v3, Theorem 1.1 and §§6–14.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

section Numbered

variable [Fintype (SimpleClass C)]
variable (rank : Fintype.card (SimpleClass C) = 5)
include rank

theorem degree_bounds (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    2 ≤ Module.finrank ℚ (dimensionField C) ∧ Module.finrank ℚ (dimensionField C) ≤ 5 := by
  refine ⟨?_,(dimensionField_degree_le_rank C).trans_eq rank⟩
  have pos : 0 < Module.finrank ℚ (dimensionField C) := Module.finrank_pos
  by_contra! small
  have h : (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ dimensionField C := by
    rw [perron_field rank irr]
    exact IntermediateField.mem_adjoin_simple_self _ _
  have one : Module.finrank ℚ (dimensionField C) = 1 := by omega
  rw [IntermediateField.finrank_eq_one_iff.mp one,IntermediateField.mem_bot] at h
  obtain ⟨q,eq⟩ := h
  apply irr
  refine (rational_globalFPDim_iff_over ℂ).mp ⟨q,?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast]
  simpa using eq.symm

/-- In the positive conjugate, invertibles and the degree of the
dimension field suffice to select a branch of the classification. -/
theorem of_pseudoUnitary (pu : IsPseudoUnitary C) :
    ∃ m : Model, Relabels (categoryRule ℂ C) (table m) := by
  by_cases ni : IsIntegralFusion (C := C) ℂ
  · exact integral_coverage rank ni
  by_cases wi : IsWeaklyIntegralFusion (C := C) ℂ
  · rcases strict_weak_rule rank wi ni with h|h
    · exact ⟨.su2Level4,h⟩
    · exact ⟨.lpr12,h⟩
  obtain ⟨lo,hi⟩ := nonintegral_orders rank ni
  interval_cases size : Nat.card (Skeleton C)ˣ
  · have perfect := (Nat.card_eq_one_iff_unique.mp size).1
    obtain ⟨low,high⟩ := degree_bounds rank wi
    interval_cases e : Module.finrank ℚ (dimensionField C)
    · exact (perfect_quadratic_impossible rank pu perfect e).elim
    · exact ⟨.adjointSU3Level4,perfect_cubic rank pu perfect e⟩
    · exact (perfect_quartic_impossible rank pu perfect e).elim
    · exact ⟨.adjointSU2Level9,perfect_quintic rank pu perfect e⟩
  · rcases involution_irrational_rule rank pu size wi with h|h
    · exact ⟨.adjointSU2Level8,h⟩
    · exact ⟨.izumiEquivariantization,h⟩
  · exact (ni (integral_of_fixed_prime rank pu Nat.prime_three size
      (fixed_three rank size)).1).elim
  · exact near_group_four rank size ni

end Numbered

/-- Every rank-five complex fusion category has exactly one of the
seventeen multiplication tables, up to a permutation of simple classes. -/
theorem classification_of_rank_five (rank : Nat.card (SimpleClass C) = 5) :
    ∃! m : Model, Relabels (categoryRule ℂ C) (table m) := by
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card] at rank
  obtain ⟨_,σ,pu⟩ := galois_pseudoUnitary_of_rank_five rank
  have unchanged := conjugate_categoryRule (C := C) σ.toRingEquiv
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  obtain ⟨m,h⟩ := of_pseudoUnitary rank pu
  rw [unchanged] at h
  exact ⟨m,h,fun _ other => eq_of_isomorphic (other.symm.trans h)⟩

theorem rank_iff_supported (P : FusionModel ℂ) :
    Nat.card (SimpleClass P.carrier) = 5 ↔ Entry.Supported entry P := by
  refine ⟨fun h => ?_,Entry.rank_of_supported entry (n := 5) (P := P) (fun _ => rfl)⟩
  exact (Entry.supported_iff_relabels entry P).mpr
    (classification_of_rank_five (C := P.carrier) h).exists

/-- The identification is a ring equivalence preserving the full basis. -/
theorem grothendieck_ring_iso (rank : Nat.card (SimpleClass C) = 5) :
    ∃ (m : Model) (φ : (table_laws m).regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 5 ≃ SimpleClass C),
      ∀ i, φ ((table_laws m).basis i) = GrothendieckRing.of (e i).rep := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨m,h,_⟩ := classification_of_rank_five rank
  obtain ⟨Q⟩ := (categorification_iff_relabels ℂ (table_laws m)).mpr h
  exact ⟨m,Q.ringEquiv,Q.indices,Q.on_basis⟩

/-- Sharp multiplicity and dimension bounds on actual categories.
The two maxima are attained by different fusion rules. -/
theorem rank_five_sharp_bounds (rank : Nat.card (SimpleClass C) = 5) :
    (∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 4) ∧
    ((∃ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep = 4) ↔
      Relabels (categoryRule ℂ C) (table .nearGroupC4) ∨
      Relabels (categoryRule ℂ C) (table .nearGroupKlein)) ∧
    fusionGlobalFPDim (C := C) ℂ ≤ 48 + 24 * Real.sqrt 3 ∧
    (fusionGlobalFPDim (C := C) ℂ = 48 + 24 * Real.sqrt 3 ↔
      Relabels (categoryRule ℂ C) (table .izumiEquivariantization)) := by
  obtain ⟨m,h,unique⟩ := classification_of_rank_five rank
  have row (n) : m = n ↔ Relabels (categoryRule ℂ C) (table n) :=
    ⟨fun e => e ▸ h,fun w => (unique n w).symm⟩
  obtain ⟨bound,maxmul⟩ := sharp_multiplicity m
  obtain ⟨dim,maxdim⟩ := sharp_global_dimension m
  refine ⟨fun i j k => (h.coefficient_le i j k).trans bound,?_,
    h.global_dimension.trans_le dim,?_⟩
  · exact (h.attains_bound bound).trans (maxmul.trans (or_congr (row _) (row _)))
  · rw [h.global_dimension]
    exact maxdim.trans (row _)

end CatLib.RankFive
