/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Topology.Manifold.PL.Basic
public import CatLib.Topology.Manifold.Triangulation
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section
/-! # Piecewise-linear homeomorphisms of oriented singular 3-manifolds -/

open Set

namespace CatLib.FusionCategory

universe u u'

variable {V : Type u} {W : Type u'} [Fintype V] [Fintype W]

/-- A piecewise-linear homeomorphism between the geometric realisations of two finite simplicial
complexes: mutually inverse piecewise-linear maps.

-/
structure PLHomeomorph (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) where
  /-- The map. -/
  toFun : (V → ℝ) → W → ℝ
  /-- The inverse map. -/
  invFun : (W → ℝ) → V → ℝ
  /-- The map sends the first realisation into the second. -/
  mapsTo : MapsTo toFun (geometricRealization K) (geometricRealization L)
  /-- The inverse sends the second realisation into the first. -/
  mapsTo_inv : MapsTo invFun (geometricRealization L) (geometricRealization K)
  /-- The inverse undoes the map. -/
  leftInvOn : LeftInvOn invFun toFun (geometricRealization K)
  /-- The map undoes the inverse. -/
  rightInvOn : RightInvOn invFun toFun (geometricRealization L)
  /-- The map is piecewise linear. -/
  isPiecewiseAffineOn : IsPiecewiseAffineOn toFun (geometricRealization K)
  /-- The inverse is piecewise linear. -/
  isPiecewiseAffineOn_inv : IsPiecewiseAffineOn invFun (geometricRealization L)

variable [DecidableEq V] [DecidableEq W]

end CatLib.FusionCategory
