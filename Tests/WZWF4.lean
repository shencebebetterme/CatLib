/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:34:03 +08:00
-/
import CatLib.Modular.WZW.F4Realizable

/-! # Short and long fundamental weights of F₄ -/

open CatLib CatLib.WZW CategoryTheory QuantumGroup QuantumGroup.Lusztig
variable {k : ℕ}

example : ∀ i : Fin 4, Realizable (DynkinType.F₄.quantumDatum 3) (Pi.single i 1) :=
  DynkinType.realizable_fundamental_F₄ 3

example (a : Weight .F₄ k) : a.highestVector ≠ 0 := a.highestVector_ne_zero_F₄

example (a : Weight .F₄ k) :
    ∃ X : DynkinType.F₄.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.exists_simple_F₄

#print axioms ShortGraph.relations
#print axioms ShortGraph.dp_basis
#print axioms ShortGraph.Matching.highest
#print axioms F4Vector.valid
#print axioms F4Short.adjoint_highest
#print axioms DynkinType.realizable_fundamental_F₄
#print axioms Weight.highestVector_ne_zero_F₄
#print axioms Weight.exists_simple_F₄
