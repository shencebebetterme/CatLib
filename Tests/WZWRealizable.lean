/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:59:29 +08:00
-/
import CatLib.Modular.WZW.Realizable
import CatLib.Modular.WZW.Multiplicity

/-! # Simple highest modules at the WZW parameter -/

open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CategoryTheory
noncomputable section

example (n : ℕ) (h : 1 ≤ n) (k : ℕ) (a : Weight (.A n h) k) :
    a.highestVector ≠ 0 := a.highestVector_ne_zero_A

example : ∃ X : (DynkinType.A 2).WeightModules 3, Simple X ∧
    ∃ x : X.obj.V, GradedHighest A2Adjoint.adjoint.val X x :=
  A2Adjoint.adjoint.exists_simple_A

example (k : ℕ) (a : Weight .E₇ k) (h : a.MinusculeSupport) :
    a.highestVector ≠ 0 := a.highestVector_ne_zero_of_minusculeSupport h

#print axioms GradedHighest.simple_factor
#print axioms Realizable.add
#print axioms Weight.highestVector_ne_zero_A
#print axioms Weight.exists_simple_A
#print axioms Weight.realizable_of_minusculeSupport
