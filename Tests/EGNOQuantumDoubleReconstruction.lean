/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:10:41 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Reconstruction

open CategoryTheory CatLib CatLib.QuantumDouble

#check CatLib.QuantumDouble.fiber
#check CatLib.QuantumDouble.isFiberFunctor
#check CatLib.QuantumDouble.reconstructed
#check CatLib.QuantumDouble.hopf
#check CatLib.QuantumDouble.finiteDimensional
#check CatLib.QuantumDouble.antipode_bijective
#check CatLib.QuantumDouble.comparison
#check CatLib.QuantumDouble.comparison_obj_ρ
#check CatLib.QuantumDouble.comparison_forget
#check CatLib.QuantumDouble.reconstruction

noncomputable section
universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H]

example : HopfAlgebra k (reconstructed k H) := inferInstance
example : FiniteDimensional k (reconstructed k H) := inferInstance
example : (comparison k H).Linear k := inferInstance
example : (comparison k H).Monoidal := inferInstance
example : (comparison k H).IsEquivalence := inferInstance
example : comparison k H ⋙ FiniteModuleRep.forget k (reconstructed k H) = fiber k H := rfl

#print axioms CatLib.QuantumDouble.isFiberFunctor
#print axioms CatLib.QuantumDouble.hopf
#print axioms CatLib.QuantumDouble.finiteDimensional
#print axioms CatLib.QuantumDouble.antipode_bijective
#print axioms CatLib.QuantumDouble.comparison_obj_ρ
#print axioms CatLib.QuantumDouble.comparison_linear
#print axioms CatLib.QuantumDouble.comparison_monoidal
#print axioms CatLib.QuantumDouble.comparison_isEquivalence
#print axioms CatLib.QuantumDouble.comparison_forget
#print axioms CatLib.QuantumDouble.reconstruction
