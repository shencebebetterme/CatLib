/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:59:16 +08:00
-/
import CatLib.TensorCategory.Module.ExactPairDominant

open CatLib CategoryTheory
#check IsExactPair
#check IsSurjectivePair
#check IsInjectivePair
#check dualTensorFunctor
#check RestrictAction.linearOfTensorFunctor
#check RestrictAction.comm_of_dominant
#check RestrictAction.mono_comparison
#check RestrictAction.exists_mono_rankOne
#check dualTensorFunctor_full_of_dominant
#check dualTensorFunctor_dominant_of_mono_counit
#check dualTensorFunctor_dominant_of_full

#print axioms CatLib.dualTensorFunctor
#print axioms CatLib.RestrictAction.linearOfTensorFunctor
#print axioms CatLib.RestrictAction.comm_of_dominant
#print axioms CatLib.RestrictAction.mono_comparison
#print axioms CatLib.RestrictAction.exists_mono_rankOne
#print axioms CatLib.dualTensorFunctor_full_of_dominant
#print axioms CatLib.dualTensorFunctor_dominant_of_mono_counit
#print axioms CatLib.dualTensorFunctor_dominant_of_full
