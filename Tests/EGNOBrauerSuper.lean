/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:10:49 +08:00
-/
module

import CatLib.RepresentationTheory.OrientedBrauer.SuperEvaluation

open CategoryTheory CatLib.OrientedBrauer

#check dimension_superSpace
#check superForm
#check evaluateSuperGL
#check evaluateSuperO
#check evaluateSuperGL_not_faithful
#check evaluateSuperO_not_faithful
#print axioms dimension_superSpace
#print axioms superForm
#print axioms superGLGenerator
#print axioms superOGenerator
#print axioms generator_no_relation
#print axioms standard_no_relation
#print axioms CatLib.TensorPermutation.not_faithful_of_no_relation
#print axioms evaluateSuperGL_not_faithful
#print axioms evaluateSuperO_not_faithful

noncomputable section
variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] (p q : ℕ)
example : (evaluateSuperGL k p q).Braided := inferInstance
example : (evaluateSuperGL k p q).Linear k := inferInstance
example : (evaluateSuperGL k p q).Additive := inferInstance
example : (evaluateSuperO k p q).Braided := inferInstance
example : (evaluateSuperO k p q).Linear k := inferInstance
example : (evaluateSuperO k p q).Additive := inferInstance
