/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:39:13 +08:00
-/
import CatLib.Modular.WZW.E8Wedge
import CatLib.Modular.WZW.F4Realizable
import CatLib.Modular.WZW.ExceptionalRealizable
import CatLib.Modular.WZW.ClassicalHighest

/-! # Exterior tensors in the adjoint and the earlier minuscule families -/

open CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig

example (k : ℕ) : Realizable (DynkinType.E₈.quantumDatum k) (Pi.single 3 1) :=
  E8Adjoint.realizable_three k

example (k : ℕ) : Realizable (DynkinType.E₈.quantumDatum k) (Pi.single 4 1) :=
  E8Adjoint.realizable_four k

example (k : ℕ) : Realizable (DynkinType.E₈.quantumDatum k) (Pi.single 5 1) :=
  E8Adjoint.realizable_five k

#print axioms WeightModule.LetterChain.highest
#print axioms E8Adjoint.realizable_three
#print axioms GradedHighest.endNode_of_bound
#print axioms Weight.realizable_classical
#print axioms Weight.realizable_F₄
#print axioms Weight.realizable_E₇
