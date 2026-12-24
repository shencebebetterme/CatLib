/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:04:07 +08:00
-/
import papers.P2001_Schauenburg_MonoidalCenterAndBimodules.Main

/-! # Schauenburg’s theorem on both native balanced tensor products -/

noncomputable section
open CategoryTheory Category Limits MonoidalCategory CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

section
open scoped CentralMonObj
variable (A : Center C) [MonObj A] [IsCommMonObj A]

section
variable [HasColimitsOfSize.{0,0} C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
attribute [local instance] Center.TensorColimits.hasSize Center.TensorColimits.leftSize
  Center.TensorColimits.rightSize

example : BraidedEquivalence (Center (RightModules (Schauenburg.carrier A))) (LocalModules A) :=
  Schauenburg.equivalence A

example : BraidedEquivalence (LocalModules A) (Center (RightModules (Schauenburg.carrier A))) :=
  (Schauenburg.equivalence A).symm

example (X : Center (RightModules (Schauenburg.carrier A))) (B : RightModules (Schauenburg.carrier A)) :
    CentralMonObj.tensorQuotient X.1 B ≫ (X.2.β B).hom.f =
      (((Schauenburg.equivalence A).equiv.functor.obj X).obj.A.2.β B.A).hom ≫
        CentralMonObj.tensorQuotient B X.1 :=
  Schauenburg.module_crossing (Schauenburg.carrier A) X B

end

section
variable [RigidCategory C] [HasCoequalizers C]
attribute [local instance] FusionCenter.centerRigid CentralMonObj.monoidalPreadditive
  CentralMonObj.monoidalLinear

example (k : Type*) [CommSemiring k] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] :
    LinearBraidedEquivalence k (Center (RightModules (Schauenburg.carrier A))) (LocalModules A) :=
  Schauenburg.rigidLinearEquivalence A k

end
end

section
variable [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
open CentralCondensation

example : (toCenter A).IsEquivalence := toCenter_isEquivalence A

example (X : Center (RightModules A)) : (toCenter A).obj (preimage A X) ≅ X :=
  recover A X

end

#print axioms Center.TensorColimits.createsShape
#print axioms Center.TensorColimits.hasSize
#print axioms Center.TensorColimits.leftSize
#print axioms Center.TensorColimits.rightSize
#print axioms Schauenburg.unitIso
#print axioms Schauenburg.tensor_fac
#print axioms Schauenburg.underlying_quotient
#print axioms Schauenburg.tensor_isIso
#print axioms Schauenburg.commutes
#print axioms Schauenburg.algebraEquivalence
#print axioms Schauenburg.modelMonoidal
#print axioms Schauenburg.model_tensor
#print axioms Schauenburg.toLocal
#print axioms Schauenburg.module_carrier
#print axioms Schauenburg.module_action
#print axioms Schauenburg.module_map
#print axioms Schauenburg.module_crossing
#print axioms Schauenburg.moduleEquivalence
#print axioms Schauenburg.module_tensor
#print axioms Schauenburg.module_unit
#print axioms Schauenburg.centralEquivalence
#print axioms Schauenburg.equivalence
#print axioms Schauenburg.linearEquivalence
#print axioms Schauenburg.rigidEquivalence
#print axioms Schauenburg.rigidLinearEquivalence
#print axioms CentralCondensation.preimage
#print axioms CentralCondensation.preimage_crossing
#print axioms CentralCondensation.recover
#print axioms CentralCondensation.toCenter_isEquivalence
#print axioms CentralCondensation.positiveEquivalence
#print axioms CentralCondensation.linearPositiveEquivalence
#print axioms CentralCondensation.centralAlgebra_connectedEtale
#print axioms CentralCondensation.localCenterEquivalence
