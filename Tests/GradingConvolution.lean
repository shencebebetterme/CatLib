/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:40:32 +08:00
-/
module

import CatLib.FusionCategory.Grading.TensorParts
import CatLib.FusionCategory.Grading.BimoduleProjector
import CatLib.FusionCategory.Grading.RelativeDegrees

/-! # Convolution with an arbitrary grading group -/

open CategoryTheory MonoidalCategory Limits CatLib
open scoped Classical
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

-- Translation of the projection on the left and on the right use
-- different products. No commutativity is assumed.
example {a g : G} (X Y : C) (h : γ.component k C a X) :
    (γ.degreeProjector (a * g)).app (X ⊗ Y) = X ◁ (γ.degreeProjector g).app Y := by
  rw [γ.degreeProjector_tensor_left h,inv_mul_cancel_left]

example {b g : G} (X Y : C) (h : γ.component k C b Y) :
    (γ.degreeProjector (g * b)).app (X ⊗ Y) = (γ.degreeProjector g).app X ▷ Y := by
  rw [γ.degreeProjector_tensor_right h,mul_inv_cancel_right]

-- Only the support is finite. No finite enumeration of G is assumed.
example (X Y : C) :
    letI := Fintype.ofFinite γ.support
    fusionFPDim k (γ.homogeneousPart 1 (X ⊗ Y)).obj =
      ∑ a : γ.support, fusionFPDim k (γ.homogeneousPart a.val X).obj *
        fusionFPDim k (γ.homogeneousPart a.val⁻¹ Y).obj := by
  let := Fintype.ofFinite γ.support
  rw [γ.homogeneousPart_fpDim_tensor]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_one]

example [Fintype γ.support] (g : G) (X Y : C) :
    (γ.homogeneousPart g (X ⊗ Y)).obj ≅ ⨁ fun a : γ.support =>
      (γ.homogeneousPart a.val X).obj ⊗ (γ.homogeneousPart (a.val⁻¹ * g) Y).obj :=
  γ.homogeneousPartTensorIso g X Y

#print axioms SupportedPart.ofSplitting
#print axioms SupportedPart.ofProjector
#print axioms SupportedPart.mapPart
#print axioms SupportedPart.ofOrthogonal
#print axioms SupportedPart.partition
#print axioms FusionGrading.degreeProjector_tensor_left
#print axioms FusionGrading.degreeProjector_tensor_right
#print axioms FusionGrading.degreeProjector_tensor
#print axioms FusionGrading.degreeProjector_tensor_support
#print axioms FusionGrading.tensorPart
#print axioms FusionGrading.homogeneousPartTensorIso
#print axioms FusionGrading.homogeneousPartTensorIso_hom_ι
#print axioms FusionGrading.homogeneousPartTensorIso_naturality
#print axioms FusionGrading.homogeneousPart_fpDim_tensor
#print axioms FusionGrading.bimodDegreeProjector
#print axioms FusionGrading.relativeProjector
