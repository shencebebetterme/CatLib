/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:45:18 +08:00
-/
module

import CatLib.TensorCategory.Module.MultifusionSandwich

noncomputable section
open CategoryTheory MonoidalOpposite CatLib

universe u
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory

example (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [MultifusionCategory k C] :
    letI := InternalHochschild.multifusionAction k C
    InternalHochschild.RegularEnvelopingAction (DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ).tensor.obj :=
  InternalHochschild.multifusionRegularEnvelopingAction k C

#check InternalHochschild.multifusionAction
#check InternalHochschild.multifusionLinearModule
#check InternalHochschild.multifusionRegularEnvelopingAction
#print axioms AdditiveEnvelope.exists_linear_monoidal_extension
#print axioms DeligneTensorProduct.exists_monoidal_of_pairs
#print axioms InternalHochschild.multifusionSandwichRepresentation
#print axioms InternalHochschild.multifusionAction
#print axioms InternalHochschild.multifusionLinearModule
#print axioms InternalHochschild.multifusionRegularEnvelopingAction
