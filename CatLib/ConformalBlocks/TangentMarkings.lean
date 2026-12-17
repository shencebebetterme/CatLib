/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Tangent-decorated marks on a complex curve -/

@[expose] public section

namespace CatLib.ConformalBlocks

open scoped Manifold

/-- A marking of the complex curve `C` indexed by `A`: distinct points with a nonzero
tangent vector at each. In Definition 6.1.4 take `A = Fin n` on a compact smooth curve. -/
structure TangentMarking (C A : Type*) [TopologicalSpace C] [ChartedSpace ℂ C] where
  /-- The point carrying each label. Injectivity keeps the marked points distinct. -/
  point : A ↪ C
  /-- The tangent vector at the point indexed by `i`. -/
  tangent (i : A) : TangentSpace 𝓘(ℂ, ℂ) (point i)
  /-- A zero vector would lose the first-order coordinate information. -/
  tangent_ne_zero (i : A) : tangent i ≠ 0

/-- A nonzero tangent `v` in the one-dimensional space `V` determines a unique
cotangent taking value 1 on it, as observed after Definition 6.1.4. -/
theorem existsUnique_normalizedCotangent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (dim : Module.finrank K V = 1) (v : V) (hv : v ≠ 0) :
    ∃! φ : Module.Dual K V, φ v = 1 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv
  refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
  ext w
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp dim w
  simp [hφ, hψ]

end CatLib.ConformalBlocks
