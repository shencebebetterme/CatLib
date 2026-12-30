/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:25:46 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.HighestExistence
import CatLib.HopfAlgebra.Quantum.IntegralSimple

/-! # Simple integral highest-weight modules for all finite type dominant weights -/

open CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig CategoryTheory

variable {k ι : Type} [Field k] (D : Datum k ι) [Fintype ι]
    (hc : D.toCartanDatum.IsFiniteType) (a : ι → ℕ)

include hc

example : Realizable D a := Realizable.of_finiteType D hc a

example : highestVector D a ≠ 0 :=
  (Realizable.of_finiteType D hc a).highestVector_ne_zero

example : ∃ (X : WeightModule D) (x : X.obj.V),
    Simple X ∧ Simple X.obj ∧ GradedHighest a X x ∧ X.HasIntegralWeights := by
  obtain ⟨X,hX,x,hx,hi⟩ := exists_simple_integral_highest D hc a
  exact ⟨X,x,hX,hi.simple_obj,hx,hi⟩

#print axioms CatLib.QuantumGroup.Lusztig.exists_simple_integral_highest
#print axioms CatLib.QuantumGroup.Lusztig.Realizable.of_finiteType
