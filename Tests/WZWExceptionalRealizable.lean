/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:15:59 +08:00
-/
import CatLib.Modular.WZW.ExceptionalRealizable

/-! # Exceptional highest modules in E₆ and E₇ -/

open CatLib CatLib.WZW CategoryTheory QuantumGroup.Lusztig
variable {k : ℕ}

example (a : Weight .E₆ k) :
    ∃ X : DynkinType.E₆.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.exists_simple_E₆

example (a : Weight .E₇ k) : a.highestVector ≠ 0 := a.highestVector_ne_zero_E₇

-- The trivalent chain, adjoint square and vertical node all occur at one parameter.
example : ∀ i : Fin 7, Realizable (DynkinType.E₇.quantumDatum 4) (Pi.single i 1) :=
  DynkinType.realizable_fundamental_E₇ (by decide)

#print axioms ChainPair.highest
#print axioms ShortPath.follow
#print axioms DynkinType.realizable_E₇_one
#print axioms DynkinType.realizable_fundamental_E₇
#print axioms Weight.highestVector_ne_zero_E₇
#print axioms Weight.exists_simple_E₇
