/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:41:32 +08:00
-/
module

public import CatLib.LieTheory.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Maps.Strict.Group
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Covering homomorphisms, closed images and homogeneous spaces -/

@[expose] public section
namespace CatLib.LieTheory
open Topology
open scoped Manifold ContDiff

section Cover
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [SimplyConnectedSpace G]

/-- For a simply connected covering group the fiber at the identity is a
discrete central subgroup and is isomorphic to the fundamental group of the base.
Inversion converts the deck action's opposite convention. -/
theorem covering_kernel (f : G →* H) (hc : IsCoveringMap f) (hs : Function.Surjective f) :
    DiscreteTopology f.ker ∧ f.ker ≤ Subgroup.center G ∧
      Nonempty (FundamentalGroup H 1 ≃* f.ker) := by
  have disc : DiscreteTopology f.ker := (hc 1).discreteTopology_fiber
  have q := (hc.isQuotientMap hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f := f) ⟨disc⟩
  exact ⟨disc, discrete_normal_le_center _, ⟨(q.fundamentalGroupEquiv
    (x := 1) ⟨1, map_one f⟩).trans (MulEquiv.inv' f.ker).symm⟩⟩

end Cover

section Closed
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H]

/-- A continuous homomorphism with closed image is a quotient map onto
its range, by the open mapping theorem applied to the range restriction. -/
theorem strict_of_closed_range (f : G →* H) (hf : Continuous f)
    (hc : IsClosed (Set.range f)) : IsStrictMap f := by
  have : LocallyCompactSpace f.range := hc.locallyCompactSpace
  have hr : Continuous f.rangeRestrict := hf.subtype_mk _
  exact (f.rangeRestrict.isOpenMap_of_sigmaCompact f.rangeRestrict_surjective hr).isQuotientMap
    hr f.rangeRestrict_surjective

/-- First isomorphism theorem with the subspace topology on a closed image. -/
noncomputable def closedRangeEquiv (f : G →* H) (hf : Continuous f)
    (hc : IsClosed (Set.range f)) : G ⧸ f.ker ≃ₜ* f.range :=
  ContinuousMulEquiv.quotientKerEquivRange (strict_of_closed_range f hf hc)

/-- A closed immersed subgroup is smoothly embedded. The countability and
local compactness assumptions are those of finite-dimensional Lie groups. -/
theorem closed_immersion_isSmoothEmbedding
    {𝕜 E F M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M] [TopologicalSpace N]
    {I : ModelWithCorners 𝕜 E M} {J : ModelWithCorners 𝕜 F N}
    [ChartedSpace M G] [ChartedSpace N H] {n : ℕ∞ω}
    (f : G →* H) (hi : Function.Injective f) (hc : IsClosed (Set.range f))
    (hm : Manifold.IsImmersion I J n f) : Manifold.IsSmoothEmbedding I J n f :=
  ⟨hm, isEmbedding_iff_isStrictMap_injective.mpr ⟨strict_of_closed_range f hm.contMDiff.continuous hc, hi⟩⟩

end Closed

/-- The canonical bijection between cosets and a transitive space is
a homeomorphism under the hypotheses of the open mapping theorem. -/
theorem homogeneous_cosets (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X] (x : X) :
    IsHomeomorph (MulAction.ofQuotientStabilizer G x) := by
  have q := QuotientGroup.isQuotientMap_mk (MulAction.stabilizer G x)
  have h : IsQuotientMap (MulAction.ofQuotientStabilizer G x ∘ QuotientGroup.mk) :=
    (isOpenMap_smul_of_sigmaCompact (G := G) x).isQuotientMap (continuous_id.smul continuous_const)
      (fun y => MulAction.exists_smul_eq G x y)
  exact isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨IsQuotientMap.of_comp q.continuous (q.continuous_iff.mpr h.continuous) h,
      MulAction.injective_ofQuotientStabilizer G x⟩

end CatLib.LieTheory
