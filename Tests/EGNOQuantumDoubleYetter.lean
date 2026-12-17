/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:21:22 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Yetter

open CatLib CatLib.QuantumDouble CategoryTheory HopfAlgebra
open scoped TensorProduct

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (Z : Center (FiniteModuleRep k H)) {ι : Type*} {κ : ι → Type*}

#check sum_action_antipode
#check coaction_action_single
#check coaction_action

example (a : H) (z : Z.1.V) (r : Coalgebra.Repr k a ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    coaction k H Z (Z.1.ρ a z) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, TensorProduct.map
        (LinearMap.mulLeft k ((s i).left j) ∘ₗ LinearMap.mulRight k (antipode k (r.right i)))
        (Z.1.ρ ((s i).right j)) (coaction k H Z z) :=
  coaction_action k H Z a z r s

#print axioms CatLib.QuantumDouble.sum_action_antipode
#print axioms CatLib.QuantumDouble.coaction_action_single
#print axioms CatLib.QuantumDouble.coaction_action
