/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:58:27 +08:00
-/
import CatLib.FusionCategory.Grading.TaggedGenerators

/-! # Tagged homogeneous generators as input for the additive envelope -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.DeligneTensorProduct
open scoped Classical
namespace TestTaggedGenerators
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

example : Mat_ γ.Homogeneous ≌ GradedVec k (simpleLabels.{u} C) :=
  γ.taggedGenerators.gradedEquivalence

example : letI := γ.taggedGenerators.abelian
    FiniteAbelianCategory k (Mat_ γ.Homogeneous) ∧ IsSplit k (Mat_ γ.Homogeneous) :=
  ⟨γ.taggedGenerators.finiteAbelian, γ.taggedGenerators.split⟩

example (X : γ.Homogeneous) (h : X.degree = 1) :
    (Xᘁ : γ.Homogeneous).degree = 1 ∧ (ᘁX : γ.Homogeneous).degree = 1 := by
  simp [h]

example (hf : γ.IsFaithful) (g : G) :
    ∃ i : simpleLabels.{u} C, (γ.taggedGenerators.obj i).degree = g ∧
      Simple ((Mat_.embedding _).obj (γ.taggedGenerators.obj i)) := by
  obtain ⟨i, hi⟩ := γ.taggedDegree_surjective hf g
  exact ⟨i, hi, γ.taggedGenerators.simple_embedding i⟩

example (hf : γ.IsFaithful) (g : G) :
    ∃ B U : γ.Homogeneous, B.degree = g⁻¹ ∧ U.degree = g ∧
      Nonempty (Retract (𝟙_ γ.Homogeneous) (B ⊗ U)) :=
  γ.taggedCover hf g

#print axioms FusionGrading.taggedGenerators
#print axioms FusionGrading.taggedUnitScalars
#print axioms FusionGrading.taggedRigid
#print axioms FusionGrading.taggedDegree_surjective_iff
#print axioms FusionGrading.taggedUnitRetract
#print axioms FusionGrading.taggedCover

end TestTaggedGenerators
