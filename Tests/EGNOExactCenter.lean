/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:49:26 +08:00
-/
import CatLib.TensorCategory.Module.ExactCenterBimodule
import CatLib.TensorCategory.Module.ExactCenterMorita

/-! Checks for EGNO 7.16.1–2 and the forward implication of 8.12.3. -/

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open CatLib CatLib.DualModuleCategory

#check simultaneousActionIsEquivalence
#check evaluationTranslationsIsEquivalence
#check bimoduleCenterEquivalence
#check bimoduleCenter_obj
#check jointLineator
#check simultaneousLineator_translation
#check dualCenterComparisonIsEquivalence
#check centerActionIsEquivalenceOfFaithful
#check centerEquivalenceOfFaithful
#check MoritaDualEquivalence.braidedCenterEquivalenceOfFaithful
#check AreCategoricallyMoritaEquivalent.equivalentCentersOfFiniteTensor

noncomputable section
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (ex : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M)

local notation "B" => BimoduleFunctor C (RightExactModuleFunctor C M M k) M M
local notation "E" => bimoduleCenterEquivalence k C M ex hf

example : (RelativeCenter.push (doubleDualAction k C M)).Monoidal := inferInstance
example : (RelativeCenter.push (doubleDualAction k C M)).Linear k := inferInstance
example : (dualCenterComparison k C M).Monoidal := inferInstance

example : Center C ≌ Bᴹᵒᵖ := E
example : (E).functor.Monoidal := inferInstance
example : (E).inverse.Monoidal := inferInstance
example : (E).functor.Additive := inferInstance
example : (E).functor.Linear k := inferInstance

example : letI := reverseBraiding (Center (DualModuleCategory C M k))
    LinearBraidedEquivalence k (Center C) (Center (DualModuleCategory C M k)) :=
  centerEquivalenceOfFaithful k hf

end

#print axioms simultaneousActionIsEquivalence
#print axioms evaluationTranslationsIsEquivalence
#print axioms bimoduleCenterEquivalence
#print axioms bimoduleCenterEquivalence_monoidal
#print axioms bimoduleCenterEquivalence_linear
#print axioms simultaneousLineator_translation
#print axioms dualCenterComparisonIsEquivalence
#print axioms dualCenterComparison_monoidal
#print axioms centerActionIsEquivalenceOfFaithful
#print axioms centerEquivalenceOfFaithful
#print axioms MoritaDualEquivalence.braidedCenterEquivalenceOfFaithful
#print axioms AreCategoricallyMoritaEquivalent.equivalentCentersOfFiniteTensor
