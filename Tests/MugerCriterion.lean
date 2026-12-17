/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:18:04 +08:00
-/
import CatLib.Modular.MugerCriterion

open CategoryTheory CatLib
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C]

example [BraidedFusionCategory ℂ C] (r : RibbonStructure C) :
    r.IsModular ℂ ↔ braidedCentralizer (⊤ : ObjectProperty C) = IsSumOfTensorUnits :=
  r.isModular_iff_isMugerNondegenerate

example [SphericalFusionCategory ℂ C] : ModularFusionCategory ℂ (Center C) :=
  SphericalFusionCategory.modularCenter C

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

example [BraidedFusionCategory k C] (r : RibbonStructure C) :
    r.IsModular k ↔ braidedCentralizer (⊤ : ObjectProperty C) = IsSumOfTensorUnits :=
  r.isModular_iff_isMugerNondegenerate_over k

example [SphericalFusionCategory k C] : ModularFusionCategory k (Center C) :=
  SphericalFusionCategory.modularCenterOver k C

#print axioms CatLib.RibbonStructure.isModular_iff_isMugerNondegenerate
#print axioms CatLib.SphericalFusionCategory.modularCenter
#print axioms CatLib.RibbonStructure.isModular_iff_isMugerNondegenerate_over
#print axioms CatLib.SphericalFusionCategory.modularCenterOver
