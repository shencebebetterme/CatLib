/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:54:19 +08:00
-/
import CatLib.TensorCategory.Module.FaithfulAction
import CatLib.TensorCategory.Basic

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib

#check faithful_actionRight_of_unit_summands
#check IsFaithfulModuleCategory.exists_faithful_actionRight_of_semisimple_unit
#check IsFaithfulModuleCategory.exists_faithful_actionRight
#check isFaithfulModuleCategory_iff_nonzero_action
#check isFaithfulModuleCategory_iff_exists_faithful_actionRight

#print axioms faithful_actionRight_of_unit_summands
#print axioms IsFaithfulModuleCategory.exists_faithful_actionRight_of_semisimple_unit
#print axioms IsFaithfulModuleCategory.exists_faithful_actionRight
#print axioms isFaithfulModuleCategory_iff_nonzero_action
#print axioms isFaithfulModuleCategory_iff_exists_faithful_actionRight

example (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (hf : IsFaithfulModuleCategory C M) : ∃ m : M, (actionRight C m).Faithful :=
  hf.exists_faithful_actionRight k
