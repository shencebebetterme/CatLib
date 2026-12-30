/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:43:08 +08:00
-/
module

import CatLib.FusionCategory.Grading.EtaleParts

/-! # Tests for projections and actual biproducts over degree fibers -/

open CategoryTheory MonoidalCategory Limits CatLib
open scoped Classical
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 5000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G)

-- No finite enumeration of G is assumed.
example (X : C) :
    letI := Fintype.ofFinite γ.support
    ∑ g : γ.support, (γ.degreeProjector g.val).app X = 𝟙 X := by
  let := Fintype.ofFinite γ.support
  exact γ.sum_degreeProjector X

section
variable (F : C ⥤ D) [F.Additive] [F.Monoidal] (dom : IsDominant F)
    {V : D ⥤ C} (a : F ⊣ V)
local notation "R" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
local notation "K" => FusionGrading.degreeKernel γ (R)
local notation "d" => FusionGrading.inducedGrading γ (R)
  (TensorConstituents.surjective_of_dominant k F dom)

-- The actual isomorphism requires no linearity or additivity hypotheses on V.
include a in
example [(K).Normal] (g : G) (Y : D) :
    letI := γ.degreeKernel_finite (R)
    letI := Fintype.ofFinite (K)
    Nonempty (V.obj ((d).homogeneousPart (QuotientGroup.mk' (K) g) Y).obj ≅
      ⨁ fun x : K => (γ.homogeneousPart (g * x.val) (V.obj Y)).obj) := by
  let := γ.degreeKernel_finite (R)
  let := Fintype.ofFinite (K)
  exact ⟨(γ.inducedAdjointPartIso F dom g a).app Y⟩
end

-- A free module is formed after summing all components in the coset.
example [BraidedCategory C] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) [(ha.degreeSupport γ).Normal] (g : G) (X : C) :
    letI := ha.degreeSupport_finite γ
    letI := Fintype.ofFinite (ha.degreeSupport γ)
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (RightModules A)
    Nonempty ((Monad.free (rightModuleMonad A)).obj
      (⨁ fun x : ha.degreeSupport γ => (γ.homogeneousPart (g * x.val) X).obj) ≅
        ((ha.moduleGrading γ).homogeneousPart (QuotientGroup.mk' (ha.degreeSupport γ) g)
          ((Monad.free (rightModuleMonad A)).obj X)).obj) := by
  let := ha.degreeSupport_finite γ
  let := Fintype.ofFinite (ha.degreeSupport γ)
  exact ⟨ha.freePartIso γ g X⟩

#print axioms biproduct_desc_lift_of_orthogonal
#print axioms exists_biproduct_of_projections
#print axioms PositiveBasis.Grading.lift_coarsen
#print axioms PositiveBasis.Grading.universal_coarsen_lift
#print axioms Semisimple.supportProjector_partition
#print axioms Semisimple.supportProjector_disjoint
#print axioms SupportedPart.partition
#print axioms SupportedPart.partition_map
#print axioms FusionGrading.sum_degreeProjector
#print axioms FusionGrading.degreeProjector_coarsen
#print axioms FusionGrading.degreeProjector_image
#print axioms FusionGrading.fiberPartIso
#print axioms FusionGrading.fiberPartIso_hom_ι
#print axioms FusionGrading.fiberPart_map
#print axioms FusionGrading.homogeneousPart_fpDim_image
#print axioms FusionGrading.degreeProjector_adjoint
#print axioms FusionGrading.adjointFiberPartIso
#print axioms FusionGrading.adjointFiberPartIso_hom_ι
#print axioms FusionGrading.degreeProjector_induced
#print axioms FusionGrading.inducedPartIso
#print axioms FusionGrading.homogeneousPart_fpDim_induced
#print axioms FusionGrading.degreeProjector_induced_adjoint
#print axioms FusionGrading.inducedAdjointPartIso
#print axioms IsConnectedEtaleAlgebraObject.free_graded
#print axioms IsConnectedEtaleAlgebraObject.module_degreeProjector
#print axioms IsConnectedEtaleAlgebraObject.carrierPartIso
#print axioms IsConnectedEtaleAlgebraObject.carrierPartIso_hom_ι
#print axioms IsConnectedEtaleAlgebraObject.freePartIso
#print axioms IsConnectedEtaleAlgebraObject.freePartIso_hom_ι
#print axioms IsConnectedEtaleAlgebraObject.fpDim_graded_free
