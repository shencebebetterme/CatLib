/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:24:15 +08:00
-/
module

import CatLib.RepresentationTheory.OrientedBrauer.Integral

open CategoryTheory CatLib.OrientedBrauer CatLib.Supergroup

#check generalLinear
#check isometryGroup
#check specializeGL
#check specializeGLGenerator
#check specializeGL_not_faithful
#check specializeO
#check specializeOGenerator
#check specializeO_not_faithful
#print axioms change_comp
#print axioms change_product
#print axioms generalLinear
#print axioms isometryGroup
#print axioms CatLib.Supergroup.Rep.natural
#print axioms CatLib.Supergroup.Rep.contragredient
#print axioms CatLib.Supergroup.Rep.pairing
#print axioms invariantForm
#print axioms specializeGL
#print axioms specializeGLGenerator
#print axioms specializeGL_not_faithful
#print axioms specializeO
#print axioms specializeOGenerator
#print axioms specializeO_not_faithful

noncomputable section
variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] (p q : ℕ)
example : (specializeGL k p q).Braided := inferInstance
example : (specializeGL k p q).Linear k := inferInstance
example : (specializeGL k p q).Additive := inferInstance
example : (specializeO k p q).Braided := inferInstance
example : (specializeO k p q).Linear k := inferInstance
example : (specializeO k p q).Additive := inferInstance
example : IsIdempotentComplete (GeneralLinearRep k p q) := inferInstance
example : IsIdempotentComplete (OrthosymplecticRep k p q) := inferInstance
