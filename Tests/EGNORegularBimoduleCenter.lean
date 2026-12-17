/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:58:03 +08:00
-/
import CatLib.TensorCategory.Module.RegularBimoduleCenterLinear

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.BimoduleFunctor

#check BimoduleFunctor.fromRelativeCenter
#check BimoduleFunctor.relativeCrossing
#check regularCenter
#check regularCenterEquivalence
#check regularCenter_rightLineator
#check regularCenter_crossing
#check regularCenter_tensorator
#check regularCenterForgetIso
#check dominant_forget_iff_evaluateUnit

variable (C D M : Type*) [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M]

example : (fromRelativeCenter C D M).IsEquivalence := inferInstance
example : (fromRelativeCenter C D M).Monoidal := inferInstance

example : (regularCenter C).IsEquivalence := inferInstance
example : (regularCenter C).Monoidal := inferInstance
example : (regularCenterEquivalence C).functor.Monoidal := inferInstance
example : (regularCenterEquivalence C).inverse.Monoidal := inferInstance
example (Z : Center C) (X : C) :
    ((regularCenter C).obj Z).unmop.toFunctor.obj X = X ⊗ Z.1 := rfl

variable (k : Type*) [Semiring k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C]

example : (regularCenter C).Linear k := inferInstance
example : (regularCenterEquivalence C).functor.Linear k := inferInstance
example : (regularCenterEquivalence C).inverse.Linear k := inferInstance
example : (regularCenter C).Additive := inferInstance
example : MonoidalLinear k (BimoduleFunctor C C C C)ᴹᵒᵖ := inferInstance
example : (BimoduleFunctor.evaluateUnit C).Linear k := inferInstance
example (T : BimoduleFunctor C C C C) : T.toFunctor.Linear k := inferInstance

#print axioms BimoduleFunctor.fromRelativeCenter
#print axioms BimoduleFunctor.relativeCrossing
#print axioms regularCenterEquivalence
#print axioms regularCenter_monoidal
#print axioms regularCenter_isEquivalence
#print axioms regularCenter_crossing
#print axioms regularCenter_tensorator
#print axioms regularCenterForgetIso
#print axioms dominant_forget_iff_evaluateUnit
#print axioms regularCenter_linear
#print axioms regularEnd_linear
