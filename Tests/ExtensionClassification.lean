/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:35:44 +08:00
-/
import CatLib.FusionCategory.Grading.Classification

/-! # Recognizing graded extensions by their marked homogeneous pieces -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
open scoped Classical
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {H K : Type (u+1)} [Category.{u} H] [Category.{u} K] [Preadditive H] [Preadditive K]
  [Linear k H] [Linear k K] [MonoidalCategory H] [MonoidalCategory K]
  [MonoidalPreadditive H] [MonoidalPreadditive K] [MonoidalLinear k H] [MonoidalLinear k K]
  (S : HomogeneousSystem k G H) (T : HomogeneousSystem k G K)

example (p : S.Comparison T) : S.grading.GradedEquivalence T.grading := p.extend

example (e : S.grading.GradedEquivalence T.grading) : S.Comparison T :=
  (S.restrict T.grading e).compare

example (X : S.grading.Homogeneous) :
    S.degree (S.canonical.tagEquivalence.inverse.obj X) = X.degree :=
  S.canonical.tagEquivalence_inverse_degree X

example {B : Type*} [Category* B] [MonoidalCategory B]
    (N : B ⥤ H) [N.Monoidal] (J : B ⥤ K) [J.Monoidal] (p : S.Comparison T)
    (i : N ⋙ p.equiv.functor ≅ J) [i.hom.IsMonoidal] :
    ∃ e : S.grading.GradedEquivalence T.grading,
      ∃ j : N ⋙ S.inclusion ⋙ e.equiv.functor ≅ J ⋙ T.inclusion, j.hom.IsMonoidal :=
  (S.gradedEquivalence_over_iff T N J).mpr ⟨p,i,inferInstance⟩

#print axioms HomogeneousSystem.Realization.tagEquivalence
#print axioms HomogeneousSystem.Realization.tagEquivalence_inverse_degree
#print axioms HomogeneousSystem.Comparison.extend
#print axioms HomogeneousSystem.Realization.compare
#print axioms HomogeneousSystem.gradedEquivalence_iff
#print axioms HomogeneousSystem.gradedEquivalence_over_iff
