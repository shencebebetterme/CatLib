/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:07:56 +08:00
-/
import CatLib.Modular.WZW.ExceptionalPair

/-! # Adjoint highest vectors in exceptional minuscule pairs -/

open CatLib CatLib.WZW CatLib.WZW.DynkinType CatLib.QuantumGroup.Lusztig CategoryTheory
noncomputable section

example {k : ℕ} (hk : 1 ≤ k) :
    ∃ X : E₆.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest (Pi.single 1 1) X x :=
  (realizable_adjoint_E₆ hk).simple

example {k : ℕ} (hk : 1 ≤ k) :
    ∃ X : E₇.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest (Pi.single 0 1) X x :=
  (realizable_adjoint_E₇ hk).simple

#print axioms DynkinType.realizable_adjoint_E₆
#print axioms DynkinType.adjoint_E₇
#print axioms DynkinType.realizable_adjoint_E₇
