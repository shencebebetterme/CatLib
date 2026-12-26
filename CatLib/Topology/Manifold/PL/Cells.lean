/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Topology.Manifold.PL.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
/-! # Cells of affineness of piecewise-affine maps -/

open Set Topology

namespace CatLib.FusionCategory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A piecewise-affine map on a compact set takes at each point the value of one of finitely many
affine maps. -/
theorem IsPiecewiseAffineOn.exists_finite_selection {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) (hs : IsCompact s) :
    ∃ A : Set (E →ᴬ[ℝ] F), A.Finite ∧ ∀ y ∈ s, ∃ g ∈ A, f y = g y := by
  choose U hU A hA hUA using hf.2
  obtain ⟨t, ht⟩ := hs.elim_nhdsWithin_subcover' U hU
  refine ⟨⋃ x ∈ t, A x.1 x.2, t.finite_toSet.biUnion fun x _ ↦ hA x.1 x.2, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  obtain ⟨g, hg, hyg⟩ := hUA x.1 x.2 y hyx
  exact ⟨g, mem_iUnion₂.2 ⟨x, hx, hg⟩, hyg⟩

/-- On a preconnected space, a continuous selection of finitely many continuous functions which
are pairwise equal or nowhere equal is one of them. -/
theorem exists_eq_of_selection {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : Type*} [Finite ι] [Nonempty X] {f : X → Y}
    (hf : Continuous f) {g : ι → X → Y}
    (hg : ∀ i, Continuous (g i)) (h : ∀ y, ∃ i, f y = g i y)
    (hdich : ∀ i j, (∃ y, g i y = g j y) → g i = g j) : ∃ i, f = g i := by
  obtain ⟨i₀, hi₀⟩ := h (Classical.arbitrary X)
  refine ⟨i₀, funext ?_⟩
  have hopen : IsOpen {y | f y = g i₀ y} := by
    have : {y | f y = g i₀ y}ᶜ = ⋃ j ∈ {j | g j ≠ g i₀}, {y | f y = g j y} := by
      ext y
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · obtain ⟨j, hj⟩ := h y
        exact ⟨j, fun he ↦ hy (he ▸ hj), hj⟩
      · rintro ⟨j, hj, hy⟩ hy'
        exact hj (hdich j i₀ ⟨y, hy.symm.trans hy'⟩)
    rw [← isClosed_compl_iff, this]
    exact (Set.toFinite _).isClosed_biUnion fun j _ ↦ isClosed_eq hf (hg j)
  exact eq_univ_iff_forall.1
    (IsClopen.eq_univ ⟨isClosed_eq hf (hg i₀), hopen⟩ ⟨_, hi₀⟩)

end CatLib.FusionCategory
