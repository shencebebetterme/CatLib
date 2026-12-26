/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IsManifold/Basic.lean
  Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel
-/
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.Algebra.ContinuousAffineMap

@[expose] public section
/-! # The piecewise-linear category -/

open Set Topology
open scoped Manifold

namespace CatLib.FusionCategory

section Affine

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map is piecewise linear on a set if it is continuous there and near each point of the set it
agrees, point by point, with one of finitely many affine maps.

-/
def IsPiecewiseAffineOn (f : E → F) (s : Set E) : Prop :=
  ContinuousOn f s ∧ ∀ x ∈ s, ∃ U ∈ 𝓝[s] x, ∃ A : Set (E →ᴬ[ℝ] F),
    A.Finite ∧ ∀ y ∈ U, ∃ g ∈ A, f y = g y

variable {f f' : E → F} {g : F → G} {s t : Set E} {u : Set F}

end Affine

end CatLib.FusionCategory
