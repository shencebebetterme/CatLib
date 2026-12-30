/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:17:48 +08:00
-/
import CatLib.FusionCategory.Center.CentralUnitKernel
import CatLib.FusionCategory.Center.UnitPairing
import CatLib.FusionCategory.Pointed.CenterForm
import CatLib.FusionCategory.Pointed.Muger

/-! # Central invertibles over an arbitrary field -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter CatLib.PointedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasScalarEnd k (𝟙_ C)]

example : GroupExtension (TensorIdentityAut C) (Skeleton (Center C))ˣ (innerHom k C).ker :=
  centralUnitsExtension k C

example : Subsingleton (Skeleton (Center C))ˣ ↔
    Subsingleton (TensorIdentityAut C) ∧ Function.Injective (innerHom k C) :=
  subsingleton_central_units_iff k C

example (h : HasScalarEnd k (𝟙_ (Center C))) (s : TensorIdentityAut C)
    (u : (Skeleton (Center C))ˣ) :
    self h (u * unitLifts C s) = self h u * TensorIdentityAut.restrictUnits k s (forgetUnits C u) :=
  self_mul_unitLifts h s u

end

section
universe u v
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D]
attribute [local instance] FusionCenter.centerRigid CentralEnd.finiteTensor

example (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    letI := finiteUnits k (Center C)
    letI := finiteUnits k (Center D)
    Nonempty ((fusionForm k (Center C)).asQuadraticMap.IsometryEquiv
      (fusionForm k (Center D)).asQuadraticMap) := h.central_isometry

example (s : TensorIdentityAut C) (u : (Skeleton (Center C))ˣ) :
    polarization (raw k (Center C)) (unitLifts C s) u =
      TensorIdentityAut.restrictUnits k s (forgetUnits C u) :=
  polarization_unitLifts (hasScalarEnd_unit k) s u

end

section
open CatLib.ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

example : Subsingleton (Skeleton (invertibles k C).centralizer.Category)ˣ ↔
    IsMugerNondegenerate (invertibles k C).Category :=
  invertibles_centralizer_perfect_iff k

example :
    letI := finiteUnits k C
    (Skeleton (invertibles k C).centralizer.Category)ˣ ≃* (fusionForm k C).radical :=
  pointedCentralizerUnitsEquiv k

end

#print axioms CatLib.HaveEquivalentCenters.central_radical
#print axioms CatLib.FusionCenter.centralUnitsExtension
#print axioms CatLib.FusionCenter.polarization_unitLifts
#print axioms CatLib.ClosedSimpleClasses.invertibles_nondegenerate_iff_metric
