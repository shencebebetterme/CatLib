/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:04:15 +08:00
-/
module

import CatLib.RepresentationTheory.OrientedBrauer.Restriction

open CategoryTheory CatLib.OrientedBrauer

#check restrictGL
#check restrictGLGenerator
#check restrictO
#check restrictSp
#print axioms HasDimension.add
#print axioms SignedForm.directSum
#print axioms SignedForm.double
#print axioms restrictGL
#print axioms restrictGLGenerator
#print axioms restrictO
#print axioms restrictSp

noncomputable section
variable {k : Type*} [CommRing k] (t : k)
example : (restrictGL t).Braided := inferInstance
example : (restrictGL t).Linear k := inferInstance
example : (restrictGL t).Additive := inferInstance
example : (restrictO t).Braided := inferInstance
example : (restrictO t).Linear k := inferInstance
example : (restrictO t).Additive := inferInstance
example : (restrictSp t).Braided := inferInstance
example : (restrictSp t).Linear k := inferInstance
example : (restrictSp t).Additive := inferInstance
