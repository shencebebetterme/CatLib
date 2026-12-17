/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:08:13 +08:00
-/
import CatLib.FusionCategory.Grading.Realization

/-! # Construct an extension and recover a given graded category -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
open scoped Classical
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {H C : Type (u+1)} [Category.{u} H] [Category.{u} C] [Preadditive H] [Linear k H]
  [MonoidalCategory H] [MonoidalPreadditive H] [MonoidalLinear k H]
  [FusionCategory k C] [Fintype (SimpleClass C)]
  (S : HomogeneousSystem k G H) (γ : FusionGrading k C G)

example : FusionCategory k S.Total := inferInstance
example : S.inclusion.Monoidal := inferInstance
example : S.grading.IsFaithful := S.faithful

example (g : G) : (GradedAdjoints.fiber S.degree g).FullSubcategory ≌ S.grading.Component g :=
  S.fiberEquivalence g

example (X Y : H) : S.grading.component k S.Total (S.degree X * S.degree Y)
    (S.inclusion.obj X ⊗ S.inclusion.obj Y) :=
  S.grading.tensor_support (S.component X) (S.component Y)

example (g : G) : InverseBimoduleCategories.{u,u+1} k (S.grading.Component 1)
    (S.grading.Component 1) (S.grading.Component g) (S.grading.Component g⁻¹) :=
  S.grading.componentInversePair S.faithful g

example (hf : γ.IsFaithful) : (γ.system hf).grading.GradedEquivalence γ := γ.reconstruct hf
example (hf : γ.IsFaithful) : (γ.reconstructNeutral hf).hom.IsMonoidal := inferInstance

#print axioms FusionGrading.ofGenerators_unique
#print axioms GradedAdjoints.schurGenerators
#print axioms SchurGenerators.fusion
#print axioms HomogeneousSystem.rigid
#print axioms HomogeneousSystem.fusion
#print axioms HomogeneousSystem.simple_degree
#print axioms HomogeneousSystem.faithful
#print axioms HomogeneousSystem.fiberEquivalence
#print axioms HomogeneousSystem.factorSystem
#print axioms HomogeneousSystem.classification
#print axioms HomogeneousSystem.classification_over
#print axioms FusionGrading.reconstruct
#print axioms FusionGrading.reconstructNeutral
