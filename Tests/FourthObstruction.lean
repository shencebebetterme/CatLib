/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:07:37 +08:00
-/
module

import CatLib.TensorCategory.Extension.BalancedObstruction
import CatLib.TensorCategory.Extension.Homogeneous
import CatLib.GroupTheory.ParityCocycle

/-! # Applications of the fourth obstruction -/

open CategoryTheory CatLib
open scoped Classical
noncomputable section
universe u

section Graded
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

/-- The sign on an odd triple modifies the actual associator of the homogeneous
category while preserving every pentagon. -/
example (γ : FusionGrading k C (Multiplicative (ZMod 2))) (hf : γ.IsFaithful) :
    ∀ Z, ((γ.homogeneousGrading hf).rescale (parityAssociator (-1 : kˣ))).PentagonAt Z :=
  (γ.pentagon_rescale_iff hf _).mpr (parityAssociator_isCocycle _ (by simp))

/-- Even a three-cochain which is not a cocycle leaves the obstruction of a
coherent homogeneous tensor category trivial. -/
example {G : Type u} [Group G] (γ : FusionGrading k C G) (hf : γ.IsFaithful)
    (j : G → G → G → kˣ) :
    ((γ.homogeneous_defect hf).rescale j).obstruction₄ = 0 := by
  rw [(γ.homogeneous_defect hf).obstruction₄_rescale, (γ.homogeneous_defect hf).obstruction₄_eq_zero_iff]
  refine ⟨1, (γ.pentagon_rescale_iff hf _).mpr ?_⟩
  intro a b c d
  simp

/-- The universal grading provides the required faithful grading without a hypothesis. -/
example (j : (fusionUniversalGradingGroup k C) → (fusionUniversalGradingGroup k C) →
    (fusionUniversalGradingGroup k C) → kˣ) :
    (∀ Z, (((fusionUniversalGrading k C).homogeneousGrading
      (fusionUniversalGrading_faithful k C)).rescale j).PentagonAt Z) ↔ IsAssociatorCocycle j :=
  (fusionUniversalGrading k C).pentagon_rescale_iff _ _

end Graded

section Lifted
open CategoryTheory.MonoidalCategory
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  {D : A.GradedStructure k G} {B : Type*} [Category* B] [MonoidalCategory B]
  [MonoidalLeftAction B C] (P : D.ModulePresentation B)

/-- Extract a pentagon correction from the cohomological vanishing criterion.
The input data supply the five individual edges, without any scalar hypothesis. -/
example (h : P.obstruction₄ = 0) :
    ∃ j : G → G → G → kˣ, ∀ Z, (D.rescale j).PentagonAt Z := by
  obtain ⟨j,hj⟩ := P.obstruction₄_eq_zero_iff.mp h
  exact ⟨j,hj⟩

end Lifted

#print axioms CatLib.FusionGrading.pentagon_rescale_iff
#print axioms CatLib.TensorReassociation.GradedStructure.HasDefect.cocycle
#print axioms CatLib.TensorReassociation.GradedStructure.ModulePresentation.obstruction₄_eq_zero_iff
#print axioms CatLib.TensorReassociation.GradedStructure.ModulePresentation.classification
