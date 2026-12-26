/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:58:57 +08:00
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Finite barycentric coordinates

The coordinates of an abstract simplicial complex live in a product of copies of ℝ.
We identify the normalized nonnegative vectors with Mathlib's finitely supported
simplex, compatibly with the product topology.
-/

@[expose] public section

noncomputable section
open Convexity

namespace CatLib

variable (ι : Type*) [Fintype ι]

/-- The standard simplex in the ambient space of real functions on a finite vertex set. -/
def barycentricSimplex : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Recover the finitely supported simplex from its barycentric coordinates. -/
def barycentricHomeomorph : barycentricSimplex ι ≃ₜ StdSimplex ℝ ι where
  toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, fun i => w.property.1 i, by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact w.property.2⟩
  invFun w := ⟨w.weights, w.nonneg, w.total_of_fintype⟩
  left_inv _ := rfl
  right_inv _ := StdSimplex.ext (Finsupp.ext fun _ => rfl)
  continuous_toFun := (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff.mpr
    continuous_subtype_val
  continuous_invFun := (continuous_pi fun i =>
    StdSimplex.continuous_weights_apply ℝ i).subtype_mk _

theorem isCompact_barycentricSimplex : IsCompact (barycentricSimplex ι) :=
  isCompact_iff_compactSpace.mpr (barycentricHomeomorph ι).symm.compactSpace

theorem isClosed_barycentricSimplex : IsClosed (barycentricSimplex ι) :=
  (isCompact_barycentricSimplex ι).isClosed

theorem single_mem_barycentricSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ barycentricSimplex ι := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h]
  · simp

end CatLib
