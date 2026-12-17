/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:10:42 +08:00
-/
import CatLib.TensorCategory.Module.MoritaCoherence
import CatLib.TensorCategory.Module.PostcomposeEquivalence

open CatLib CatLib.DualModuleCategory

#check RightExactModuleFunctor.postcompose_isEquivalence
#check moritaHomCompIso_natural_left
#check moritaHomCompIso_natural_right
#check moritaHom_associativity
#check moritaHom_left_unitality
#check moritaHom_right_unitality

#print axioms CatLib.RightExactModuleFunctor.postcompose_isEquivalence
#print axioms CatLib.DualModuleCategory.moritaHomCompIso_natural_left
#print axioms CatLib.DualModuleCategory.moritaHomCompIso_natural_right
#print axioms CatLib.DualModuleCategory.moritaHom_associativity
#print axioms CatLib.DualModuleCategory.moritaHom_left_unitality
#print axioms CatLib.DualModuleCategory.moritaHom_right_unitality
