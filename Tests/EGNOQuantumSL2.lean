/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:10:36 +08:00
-/
import CatLib.HopfAlgebra.Quantum.SL2.Uniqueness

/-! EGNO 5.6.2 and Exercise 5.6.3, on the actual quotient algebra. -/
open CatLib QuantumSL2 QuantumSL2Generator
open scoped TensorProduct

variable {k : Type*} [Field k] (q : kˣ)

noncomputable example : HopfAlgebra k (QuantumSL2 q) := inferInstance
example : HasBijectiveAntipode k (QuantumSL2 q) := hasBijectiveAntipode q

example : Coalgebra.comul (R := k) (gen q E) =
    gen q E ⊗ₜ[k] gen q K + 1 ⊗ₜ[k] gen q E := comul_gen q E
example : Coalgebra.comul (R := k) (gen q F) =
    gen q F ⊗ₜ[k] 1 + gen q Kinv ⊗ₜ[k] gen q F := comul_gen q F
example : HopfAlgebra.antipode k (gen q E) = -(gen q E * gen q Kinv) :=
  antipode_gen q E
example : HopfAlgebra.antipode k (gen q F) = -(gen q K * gen q F) :=
  antipode_gen q F
example : HopfAlgebra.antipode k (gen q K) = gen q Kinv := antipode_gen q K

#print axioms QuantumSL2.delta_relations
#print axioms QuantumSL2.anti_relations
#print axioms QuantumSL2.hopfAlgebra
#print axioms QuantumSL2.antipode_sq
#print axioms QuantumSL2.hasBijectiveAntipode
#print axioms QuantumSL2.unique
