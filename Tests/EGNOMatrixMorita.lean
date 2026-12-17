/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:41:05 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.MatrixMorita

open CategoryTheory CatLib CatLib.FiniteModuleRep
open scoped TensorProduct ModuleCat
universe u v

variable (k : Type u) (W : Type v) [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Nontrivial W]

#check matrixFunctor
#check matrixTensorEquiv
#check matrixFunctor_ρ
#check matrixFunctor_ρ_tmul
#check matrixFunctor_map
#check matrixFunctor_map_tmul
#check MatrixMorita.multiplicityEquiv
#check MatrixMorita.multiplicityIso
#check matrixEquivalence

example : (matrixFunctor k W).Linear k := inferInstance
example : (matrixFunctor k W).IsEquivalence := inferInstance

example (V : FGModuleCat.{u} k) (a : Module.End k W) (x : V) (w : W) :
    ((matrixEquivalence k W).functor.obj V).ρ a ((matrixTensorEquiv k W V).symm (x ⊗ₜ[k] w)) =
      (matrixTensorEquiv k W V).symm (x ⊗ₜ[k] a w) :=
  matrixFunctor_ρ_tmul k W V a x w

#print axioms CatLib.FiniteModuleRep.matrixFunctor_ρ_tmul
#print axioms CatLib.FiniteModuleRep.matrixFunctor_map_tmul
#print axioms CatLib.FiniteModuleRep.matrixFunctor_linear
#print axioms CatLib.FiniteModuleRep.MatrixMorita.multiplicityEquiv
#print axioms CatLib.FiniteModuleRep.MatrixMorita.fullyFaithful
#print axioms CatLib.FiniteModuleRep.matrixFunctor_isEquivalence
#print axioms CatLib.FiniteModuleRep.matrixEquivalence
