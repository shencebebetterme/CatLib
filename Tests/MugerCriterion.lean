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

#print axioms CatLib.RibbonStructure.isModular_iff_isMugerNondegenerate
#print axioms CatLib.SphericalFusionCategory.modularCenter
