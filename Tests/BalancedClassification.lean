/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:22:14 +08:00
-/
import CatLib.FusionCategory.Grading.BalancedClassification

/-! # Reconstruction and detection of graded equivalences -/

noncomputable section
open CategoryTheory CatLib
open scoped Classical
attribute [local instance] FusionGrading.neutralFusionCategory
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G) (δ : FusionGrading k D G)
    (hf : γ.IsFaithful) (hd : δ.IsFaithful)

example : (γ.picardMultiplication hf).CompatibleReassociation (γ.picardReassociation hf) :=
  γ.picardReassociation_compatible hf
example : (γ.picardMultiplication hf).obstruction₄
    (γ.picardReassociation_compatible hf).hasReassociation = 0 :=
  γ.picard_obstruction₄_eq_zero hf

variable [Finite G]

example : (γ.balancedSystem hf).grading.GradedEquivalence γ := γ.balancedReconstruction hf
example : γ.GradedEquivalence (γ.balancedSystem hf).grading := (γ.balancedReconstruction hf).symm
example : Nonempty (γ.GradedEquivalence δ) ↔
    Nonempty ((γ.balancedSystem hf).Comparison (δ.balancedSystem hd)) :=
  γ.balancedClassification δ hf hd

#print axioms FusionGrading.picardReassociation_compatible
#print axioms FusionGrading.picardPentagon
#print axioms FusionGrading.picard_obstruction₄_eq_zero
#print axioms FusionGrading.balancedReconstruction
#print axioms FusionGrading.balancedClassification
#print axioms PicardMultiplication.CompatibleReassociation.classification_over
