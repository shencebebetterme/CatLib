/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.Weights
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Weyl chambers as intersections of open half-spaces -/

@[expose] public section

namespace CatLib.LieTheory

open Set

variable {ι M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)

omit [FiniteDimensional ℝ M] in
/-- The vectors on the same strict side of each coroot hyperplane as `t` form a convex set.
This is the intersection of the open half-spaces cut out by the signed coroot functionals. -/
theorem convex_rootSignRegion (t : M) :
    Convex ℝ {v | ∀ i, 0 < P.coroot' i t * P.coroot' i v} := by
  rw [show {v | ∀ i, 0 < P.coroot' i t * P.coroot' i v} =
    ⋂ i, {v | 0 < P.coroot' i t * P.coroot' i v} by ext; simp]
  apply convex_iInter
  intro i
  exact convex_halfSpace_gt (P.coroot' i t • P.coroot' i).isLinear 0

/-- For a regular point `t` of the root pairing `P`, the Weyl chamber containing `t`
consists of the vectors where every coroot functional has the same sign as at `t`. -/
theorem weylChamberAt_eq_signRegion {t : M} (ht : ∀ i, P.coroot' i t ≠ 0) :
    weylChamberAt P t = {v | ∀ i, 0 < P.coroot' i t * P.coroot' i v} := by
  apply Subset.antisymm
  · intro v hv i
    let f (z : M) := P.coroot' i t * P.coroot' i z
    have hct : Continuous f := continuous_const.mul (P.coroot' i).continuous_of_finiteDimensional
    have factorPos : 0 < f t := mul_self_pos.mpr (ht i)
    by_contra! hle
    have htC : t ∈ weylChamberAt P t := mem_connectedComponentIn ht
    have pre : IsPreconnected (weylChamberAt P t) := isPreconnected_connectedComponentIn
    obtain ⟨z, hz, hzero⟩ := pre.intermediate_value hv htC hct.continuousOn
      (show 0 ∈ Icc (f v) (f t) from ⟨hle, factorPos.le⟩)
    have hreg : ∀ j, P.coroot' j z ≠ 0 := connectedComponentIn_subset _ t hz
    exact (mul_ne_zero (ht i) (hreg i)) hzero
  · apply (convex_rootSignRegion P t).isPreconnected.subset_connectedComponentIn
    · exact fun i ↦ mul_self_pos.mpr (ht i)
    · intro v hv i
      exact right_ne_zero_of_mul (hv i).ne'

/-- Two regular points of the root system `P` determine the same Weyl chamber precisely when
they give the same set of positive roots. Every polarization and chamber is represented by such
a point, giving Kirillov's correspondence. -/
theorem weylChamberAt_eq_iff_positiveRoots_eq {s t : M}
    (hs : ∀ i, P.coroot' i s ≠ 0) (ht : ∀ i, P.coroot' i t ≠ 0) :
    weylChamberAt P s = weylChamberAt P t ↔
      {i | 0 < P.coroot' i s} = {i | 0 < P.coroot' i t} := by
  have hsC : s ∈ weylChamberAt P s := mem_connectedComponentIn hs
  constructor
  · intro heq
    rw [heq, weylChamberAt_eq_signRegion P ht] at hsC
    ext i
    rcases (mul_pos_iff.mp (hsC i)) with ⟨htpos, hspos⟩ | ⟨htneg, hsneg⟩
    · exact ⟨fun _ ↦ htpos, fun _ ↦ hspos⟩
    · exact iff_of_false hsneg.not_gt htneg.not_gt
  · intro hpos
    have hmem : s ∈ weylChamberAt P t := by
      rw [weylChamberAt_eq_signRegion P ht]
      intro i
      have heq : 0 < P.coroot' i s ↔ 0 < P.coroot' i t := Set.ext_iff.mp hpos i
      rcases (hs i).lt_or_gt with hneg | hgt
      · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt (heq.not.mp hneg.not_gt)) (ht i)) hneg
      · exact mul_pos (heq.mp hgt) hgt
    exact (connectedComponentIn_eq hmem).symm

end CatLib.LieTheory
