/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:45:29 +08:00
-/
import CatLib.FusionCategory.Grading.MarkingEquivalence

/-! Equivalences of graded categories over a fixed neutral category. -/
noncomputable section
open CategoryTheory CatLib CatLib.FusionGrading
open scoped Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

example (X : Model k G) (j : X.Marking B) : MarkedModel k G B :=
  ⟨X,j⟩

example (X : Model k G) (j : X.Marking B) : B ≌ X.grading.Component 1 :=
  j.equivalence

example (X : Model k G) (j : X.Marking B) :
    j.equivalence.functor.Linear k := inferInstance

example (X : Model k G) (j : X.Marking B) :
    ∃ i : j.equivalence.functor ⋙ (X.grading.component k X.category.carrier 1).ι ≅ j.functor,
      i.hom.IsMonoidal :=
  ⟨j.inclusionIso, inferInstance⟩

example (X : MarkedModel k G B) (Y : X.model.category.carrier) :
    X.marking.functor.essImage Y ↔
      X.model.grading.component k X.model.category.carrier 1 Y :=
  X.marking.image Y

example (X Y : MarkedModel k G B) (e : X.model.grading.GradedEquivalence Y.model.grading)
    (i : X.marking.functor ⋙ e.equiv.functor ≅ Y.marking.functor) [i.hom.IsMonoidal] :
    X.classOf = Y.classOf :=
  (X.classOf_eq_iff Y).mpr ⟨e,i,inferInstance⟩

example (X Y : MarkedModel k G B) (h : X.classOf = Y.classOf) :
    ∃ e : Y.model.grading.GradedEquivalence X.model.grading,
      ∃ i : Y.marking.functor ⋙ e.equiv.functor ≅ X.marking.functor, i.hom.IsMonoidal :=
  (Y.classOf_eq_iff X).mp h.symm

#print axioms CatLib.FusionGrading.MarkedModel.equivalence
#print axioms CatLib.FusionGrading.MarkedModel.classOf_eq_iff
#print axioms CatLib.FusionGrading.Model.Marking.equivalence
#print axioms CatLib.FusionGrading.Model.Marking.inclusionIso
