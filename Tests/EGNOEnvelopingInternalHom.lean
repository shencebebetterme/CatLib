/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:18:14 +08:00
-/
module

import CatLib.FusionCategory.Center.EnvelopingInternalHom

open CategoryTheory MonoidalCategory MonoidalOpposite Limits CatLib CatLib.InternalHochschild

#check envelopingInternalHomIso
#check envelopingInternalHomWitness
#check multifusionEnvelopingInternalHom

universe u
section
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts FiniteAbelianCategory.finite_simples Fintype.ofFinite
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory
  multifusionAction multifusionLinearModule

-- Check the actual exterior summands and their dual order as printed in (9.3).
noncomputable example (V W : C) : ModuleInternalHom (DeligneTensorProduct.FusionProduct k C Cᴹᵒᵖ) V W
    (⨁ fun i : SimpleClass C => (DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ).tensor.obj.obj
      (i.rep,mop ((ᘁV : C) ⊗ ((ᘁi.rep : C) ⊗ W)))) :=
  multifusionEnvelopingInternalHom k C V W

end

#print axioms envelopingInternalHomIso
#print axioms multifusionEnvelopingInternalHom
