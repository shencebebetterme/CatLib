/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:02:20 +08:00
-/
import CatLib.Topology.Homotopy.MappingSpace

/-! # Homotopy finite mapping spaces and state dimensions -/

open Topology

variable {X : Type*} [TopologicalSpace X] (hX : IsPiFinite X)
  (S : Type*) [TopologicalSpace S] [CompactSpace S] [T2Space S]

include hX

example (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] :
    IsPiFinite C(S, X) := hX.continuousMap S n

example (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] :
    Finite (ZerothHomotopy C(S, X)) ∧
      Finite (Quot (ContinuousMap.Homotopic : C(S, X) → C(S, X) → Prop)) ∧
      FiniteDimensional ℂ (ZerothHomotopy C(S, X) → ℂ) ∧
      Module.finrank ℂ (ZerothHomotopy C(S, X) → ℂ) = Nat.card (ZerothHomotopy C(S, X)) :=
  hX.mappingStates S n ℂ

example (x : X) : {i : ℕ | Nat.card (π_ (i+1) X x) ≠ 1}.Finite ∧
    ∀ y : X, Joined x y → homotopyWeight X x = homotopyWeight X y :=
  ⟨hX.finite_setOf_card_ne_one x, fun _ h => homotopyWeight_eq_of_joined h⟩

#print axioms Topology.IsPiFinite.continuousMap
#print axioms Topology.IsPiFinite.mappingStates
#print axioms Topology.IsPiFinite.homotopyCardinality_pos
#print axioms Topology.homotopyWeight_eq_of_joined
