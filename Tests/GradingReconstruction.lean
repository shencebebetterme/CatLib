/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:54:48 +08:00
-/
import CatLib.FusionCategory.Grading.HomogeneousEnvelope

/-! # Graded equivalences determined on homogeneous objects -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
open scoped Classical
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C]
  [FusionCategory k D] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
  (γ : FusionGrading k C G) (δ : FusionGrading k D G)

example : Mat_ γ.Homogeneous ≌ C := γ.homogeneousEquivalence
example : γ.homogeneousEquivalence.functor.Monoidal := inferInstance
example : γ.homogeneousEquivalence.functor.Linear k := inferInstance

example (h : γ.HomogeneousComparison δ) : h.comparison.hom.IsMonoidal := inferInstance

example (h : γ.HomogeneousComparison δ) (g : G) (X : C) :
    δ.component k D g (h.extend.equiv.functor.obj X) ↔ γ.component k C g X :=
  h.extend.component_iff g X

example (e : γ.GradedEquivalence δ) :
    γ.homogeneousInclusion ⋙ e.restrict.extend.equiv.functor ≅
      γ.homogeneousInclusion ⋙ e.equiv.functor := e.restrict.comparison

#print axioms CatLib.FusionGrading.homogeneousEquivalence
#print axioms CatLib.FusionGrading.HomogeneousComparison.comparison
#print axioms CatLib.FusionGrading.GradedEquivalence.component_iff
#print axioms CatLib.FusionGrading.gradedEquivalence_iff
#print axioms CatLib.FusionGrading.gradedEquivalence_over_iff
