/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:15:05 +08:00
-/
import CatLib.TensorCategory.Module.BraidedInductionGeneral
import CatLib.TensorCategory.Module.BraidedInductionExact
import CatLib.TensorCategory.Module.DualCenterBraiding

open CatLib CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite

noncomputable section

variable (C M : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* M] [MonoidalLeftAction C M]

example : (ModuleFunctor.braidedInduction C M).Monoidal := inferInstance
example : (ModuleFunctor.reverseBraidedInduction C M).Monoidal := inferInstance

end

#print axioms ModuleFunctor.instMonoidalMonoidalOppositeBraidedInduction
#print axioms ModuleFunctor.instMonoidalMonoidalOppositeReverseBraidedInduction
#print axioms ModuleFunctor.translationFunctorIso
#print axioms DualModuleCategory.positiveInduction_constraint
#print axioms DualModuleCategory.negativeInduction_constraint
#print axioms DualModuleCategory.positive_isTensorFunctor
#print axioms DualModuleCategory.negative_isTensorFunctor
#print axioms DualModuleCategory.faithful_of_nonzero
