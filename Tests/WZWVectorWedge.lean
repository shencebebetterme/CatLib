import CatLib.Modular.WZW.VectorWedge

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

#print axioms QuantumGroup.MinusculeOrbit.wedge_pair
#print axioms QuantumGroup.MinusculeOrbit.VectorChain.highest
#print axioms Weight.highestVector_ne_zero_C
#print axioms Weight.highestVector_ne_zero_D
#print axioms Weight.exists_simple_C
#print axioms Weight.exists_simple_D
