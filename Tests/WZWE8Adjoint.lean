/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:39:07 +08:00
-/
import CatLib.Modular.WZW.E8Contraction

/-! # The adjoint module, its paired highest tensor and the A₇ contraction -/

open CatLib CatLib.WZW QuantumGroup QuantumGroup.Lusztig

example (k : ℕ) : GradedHighest (Pi.single 7 1) (E8Adjoint.adjoint k)
    (E8Vector.graph.basis (DynkinType.E₈.quantumDatum k) E8Vector.valid 0) :=
  E8Adjoint.highest k

example (k : ℕ) : Realizable (DynkinType.E₈.quantumDatum k) (Pi.single 0 1) :=
  E8Adjoint.realizable_zero k

example (k : ℕ) : Realizable (DynkinType.E₈.quantumDatum k) (Pi.single 1 1) :=
  E8Adjoint.realizable_one k

example (k : ℕ) : Realizable (DynkinType.E₈.quantumDatum k) (Pi.single 2 1) :=
  E8Adjoint.realizable_two k

#print axioms E8Vector.valid
#print axioms E8Adjoint.highest
#print axioms E8Adjoint.first_highest
#print axioms E8Adjoint.realizable_two
#print axioms ShortPath.follow_of_bound
#print axioms E8Adjoint.realizable_one
