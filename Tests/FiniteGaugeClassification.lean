/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:15:37 +08:00
-/
import CatLib.TQFT.ClassifyingSpace

/-! # Classifying finite gauge fields on compact manifolds -/

open Topology CatLib.FiniteGauge

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X]
  (hX : CatLib.IsEilenbergMacLaneOne G X) (d : ℕ) (M : Type*) [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

include hX

example : IsPiFiniteOfLevel 1 X := hX.isPiFiniteOfLevel

example : IsPiFiniteOfLevel 1 C(M, X) :=
  ((classifyingSpace_isUntwistedDijkgraafWitten G X hX ℂ).1 d M).1

example : homotopyCardinality C(M, X) = partitionFunction G M :=
  ((classifyingSpace_isUntwistedDijkgraafWitten G X hX ℂ).1 d M).2.2.1

example [ConnectedSpace M] (m : M) :
    homotopyCardinality C(M, X) = (Nat.card (FundamentalGroup M m →* G) : ℚ) / Nat.card G :=
  (((classifyingSpace_isUntwistedDijkgraafWitten G X hX ℂ).1 d M).2.2.2 m).2

#print axioms Topology.classifyingSpace_isUntwistedDijkgraafWitten
#print axioms CatLib.HomotopyFinite.homotopyCardinality_eq_partitionFunction
#print axioms CatLib.HomotopyFinite.homotopyCardinality_continuousMap
#print axioms CatLib.HomotopyFinite.pullback_class_eq
