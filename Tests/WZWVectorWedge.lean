/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:36 +08:00
-/
import CatLib.Modular.WZW.ExceptionalWedge

/-! # Simple highest modules from quantum exterior tensors -/

open CatLib CatLib.WZW CategoryTheory QuantumGroup.Lusztig
variable {n k : ℕ}

example (hn : 2 ≤ n) (a : Weight (.C n hn) k) : a.highestVector ≠ 0 :=
  a.highestVector_ne_zero_C

example (hn : 4 ≤ n) (a : Weight (.D n hn) k) :
    ∃ X : (DynkinType.D n hn).WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.exists_simple_D

-- A non-minuscule fundamental weight at level one.
example : Realizable ((DynkinType.C 4).quantumDatum 1) (Pi.single 3 1) :=
  DynkinType.realizable_fundamental_C (by decide) le_rfl _

-- In D the exterior chain reaches the trivalent node.
example : Realizable ((DynkinType.D 5).quantumDatum 2) (Pi.single 2 1) :=
  DynkinType.realizable_fundamental_D (by decide) (by decide) _

example (a : Weight .E₆ k) : a.highestVector ≠ 0 := a.highestVector_ne_zero_E₆

example (a : Weight .E₇ k) (h₁ : a.val 1 = 0) (h₂ : a.val 2 = 0) :
    Realizable (DynkinType.E₇.quantumDatum k) a.val := a.realizable_E₇_of_support h₁ h₂

#print axioms QuantumGroup.MinusculeOrbit.wedge_pair
#print axioms QuantumGroup.MinusculeOrbit.VectorChain.highest
#print axioms Weight.highestVector_ne_zero_C
#print axioms Weight.highestVector_ne_zero_D
#print axioms Weight.exists_simple_C
#print axioms Weight.exists_simple_D
#print axioms Weight.exists_simple_E₆
#print axioms Weight.realizable_E₇_of_support
