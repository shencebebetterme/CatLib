/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:04:18 +08:00
-/
module

public import CatLib.LieTheory.OpenSubgroup
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Local openness from a surjective manifold differential

Kirillov, Corollary 2.10(2). -/

@[expose] public section

open scoped Topology ContDiff Manifold
open Filter Set
namespace CatLib.LieTheory

variable {𝕜 E F H H' M N : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E H}
    {J : ModelWithCorners 𝕜 F H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- The range of a continuously differentiable map from a boundaryless manifold contains a
neighborhood of its value at every point where its differential is surjective. -/
theorem range_mem_nhds_of_surjective_mfderiv {f : M → N} {x : M}
    (hf : ContMDiffAt I J 1 f x) (hs : Function.Surjective (mfderiv I J f x)) :
    range f ∈ 𝓝 (f x) := by
  let e := extChartAt I x
  let d := extChartAt J (f x)
  let φ := writtenInExtChartAt I J x f
  have hc : ContDiffAt 𝕜 1 φ (e x) := by
    simpa only [e, φ, writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hf).2
  have hsur : Function.Surjective (fderiv 𝕜 φ (e x)) := by
    simp only [mfderiv, hf.mdifferentiableAt one_ne_zero, ↓reduceIte, I.range_eq_univ,
      fderivWithin_univ] at hs
    intro y
    obtain ⟨v, hv⟩ := hs ((tangentSpaceCastModel J (f x)).symm y)
    exact ⟨tangentSpaceCastModel I x v, (tangentSpaceCastModel J (f x)).symm.injective hv⟩
  have hop := (hc.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsur)
  have hφ : φ (e x) = d (f x) := by simp [φ, e, d, writtenInExtChartAt, mfld_simps]
  rw [hφ] at hop
  have hy : {z | d.symm z ∈ range f} ∈ 𝓝 (d (f x)) := by
    rw [← hop, Filter.mem_map]
    have ht : Tendsto (fun y ↦ f (e.symm y)) (𝓝 (e x)) (𝓝 (f x)) :=
      hf.continuousAt.tendsto.comp (by
        simpa only [e, (extChartAt I x).left_inv (mem_extChartAt_source x)] using
          (continuousAt_extChartAt_symm (I := I) x).tendsto)
    filter_upwards [ht (extChartAt_source_mem_nhds (I := J) (f x))] with y hy
    exact ⟨e.symm y, (d.left_inv hy).symm⟩
  have hh := (continuousAt_extChartAt (I := J) (f x)).preimage_mem_nhds hy
  filter_upwards [hh, extChartAt_source_mem_nhds (I := J) (f x)] with y hy hs
  change d.symm (d y) ∈ range f at hy
  rwa [d.left_inv hs] at hy

/-- A Lie group homomorphism with surjective differential at the identity maps onto its
connected target. Only first-order regularity near the identity is needed. -/
theorem surjective_of_surjective_mfderiv_one [Group M] [Group N] [IsTopologicalGroup N]
    [ConnectedSpace N] (f : M →* N) (hf : ContMDiffAt I J 1 f 1)
    (hs : Function.Surjective (mfderiv I J f 1)) : Function.Surjective f := by
  apply surjective_of_identity_nhds_range
  simpa using range_mem_nhds_of_surjective_mfderiv hf hs

end CatLib.LieTheory
