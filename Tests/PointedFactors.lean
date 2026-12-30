/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:21:04 +08:00
-/
import CatLib.FusionCategory.Center.PointedFactors

/-! Regression tests for Müger splittings, universal degree and center factors. -/
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
open CatLib.ClosedSimpleClasses CatLib.PointedBraiding
open scoped Classical
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]

section
variable [FusionCategory k C]

example (S T : ClosedSimpleClasses k C)
    (m : TensorCategory.IsDeligneProduct k (S.property.ι.prod T.property.ι ⋙ tensor C)) :
    S ⊓ T = trivial k :=
  S.inf_eq_trivial_of_isDeligneProduct T m

end

section
variable [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

example (S : ClosedSimpleClasses k C) :
    TensorCategory.IsDeligneProduct k S.multiplication ↔ S ⊓ S.centralizer = trivial k :=
  S.isDeligneProduct_multiplication_iff.trans S.nondegenerate_iff_inf_centralizer

example (nd : IsMugerNondegenerate C) :
    letI := finiteUnits k C
    (fusionUniversalGrading k C).unitDegree.ker = (fusionForm k C).radical :=
  universal_unitDegree_ker k nd

example (nd : IsMugerNondegenerate C) :
    Function.Surjective (fusionUniversalGrading k C).unitDegree ↔
    Subsingleton (Skeleton (fusionUniversalGrading k C).neutralClasses.Category)ˣ :=
  (pointed_product_iff_surjective k nd).symm.trans (pointed_product_iff_perfect k nd)

end

attribute [local instance] centerRigid fusionOfCenter braidedOfCenter
variable [FusionCategory k C] [FusionCategory k D] [IsFusionCategory k (Center C)]
    [Fintype (SimpleClass (Center C))] [Fintype (SimpleClass (Center D))]
universe u v

example :
    letI := finiteUnits k (Center C)
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    TensorCategory.IsDeligneProduct k (invertibles k (Center C)).multiplication ↔
      Function.Injective (unitRestriction k C) ∧
      (fixedInnerForm (hasScalarEnd_unit k (C := Center C))).IsMetric :=
  FusionCenter.pointed_product_iff k C

example (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    letI := h.center_isFusion_iff.mp inferInstance
    Nonempty (LinearBraidedEquivalence k (fusionUniversalGrading k (Center C)).neutralClasses.Category
      (fusionUniversalGrading k (Center D)).neutralClasses.Category) :=
  h.pointed_factors.2

example (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    letI := h.center_isFusion_iff.mp inferInstance
    TensorCategory.IsDeligneProduct k (invertibles k (Center C)).multiplication ↔
      TensorCategory.IsDeligneProduct k (invertibles k (Center D)).multiplication :=
  h.pointed_product_iff
