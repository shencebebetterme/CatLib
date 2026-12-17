/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:04:13 +08:00
-/
import CatLib.TensorCategory.Center.FiniteInducedModules

noncomputable section
open CategoryTheory CatLib
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FiniteTensorCategory k C]
attribute [local instance] FusionCenter.centerRigid

example : C ≌ RightModules (TensorFunctor.inducedUnitAlgebra (CentralEnd.finiteAdjunction k C).2).X :=
  CentralEnd.inducedModulesEquivalence k (CentralEnd.finiteAdjunction k C).2

#check CentralEnd.inducedModulesEquivalenceMonoidal
#check RightModules.preservesCoequalizers_tensorRight
#print axioms CentralEnd.inducedModulesEquivalence
#print axioms CentralEnd.inducedModulesEquivalenceMonoidal
