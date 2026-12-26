/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:33:58 +08:00
-/
import CatLib.FusionCategory.Pointed.Isometry

noncomputable section
open CategoryTheory CatLib CatLib.AbelianThreeCocycle

universe u

example (k : Type u) [Field k] [IsAlgClosed k] :
    PointedBraidedFusion k ≌ CatLib.PreMetricGroup k := PointedBraidedFusion.classification k

-- The degree homomorphism may collapse every degree.
example (k : Type) [Field k] (G : Type) [CommGroup G] :
    let v : cocycles G kˣ := 1
    letI := GradedVec.twistedBraiding v.property
    ∃ (F : Vec v ⥤ Vec v) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided),
      ∀ a : G, Nonempty (F.obj (GradedVec.line k a) ≅ GradedVec.line k (1 : G)) :=
  exists_functor_of_isometry (1 : G →* G) 1 1 (fun _ => rfl)

#print axioms GradedVec.Pushforward.tensorIso
#print axioms GradedVec.Pushforward.unitIso
#print axioms GradedVec.Pushforward.associativity
#print axioms pushforwardBraided
#print axioms exists_functor_of_isometry
#print axioms degreeMap_isometry
#print axioms PointedBraidedFusion.Arrow.isTensorFunctor
#print axioms PointedBraidedFusion.classification
#print axioms PointedBraidedFusion.classificationOnModels
#print axioms PointedBraiding.fusionForm_of_presentation
#print axioms PointedBraidedFusion.classification_fusionForm

-- Neither the category universes nor their hom universes have to agree.
example {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [PointedFusionCategory k C] [PointedFusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    (e : (Skeleton C)ˣ ≃* (Skeleton D)ˣ)
    (h : letI := PointedBraiding.finiteUnits k C
         letI := PointedBraiding.finiteUnits k D
         ∀ x, (PointedBraiding.fusionForm k C).q x = (PointedBraiding.fusionForm k D).q (e x)) :
    ∃ E : LinearBraidedEquivalence k C D, ∀ x, Nonempty
      (E.equiv.functor.obj (PointedBraiding.rep x) ≅ PointedBraiding.rep (e x)) :=
  (PointedBraiding.exists_equivalence_on_units_iff e).mpr h

-- Perfectness needs no characteristic or algebraic closure hypothesis.
example {G k : Type*} [CommGroup G] [Finite G] [Field k] (Q : PreMetricForm k G) (h : Q.IsMetric) :
    Function.Bijective Q.asQuadraticMap.polarBilin :=
  Q.isMetric_iff_bijective.mp h

#print axioms PointedBraiding.braided_equivalent_iff_isometry
#print axioms PointedBraiding.preMetricGroupOf
#print axioms PointedBraiding.graded_equivalence_delta
#print axioms PointedBraiding.muger_iff_perfect

-- This pushforward may collapse degrees, even for infinite gradings over a
-- field that is not algebraically closed.
example (k G H : Type u) [Field k] [CommGroup G] [CommGroup H] (f : G →* H) :
    let v : cocycles G kˣ := 1
    let w : cocycles H kˣ := 1
    letI := GradedVec.twistedBraiding v.property
    letI := GradedVec.twistedBraiding w.property
    ∃ (F : Vec v ⥤ Vec w) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided), F.Faithful ∧
      (∀ a, Nonempty (F.obj (GradedVec.line k a) ≅ GradedVec.line k (f a))) ∧
      (F.Full ↔ Function.Injective f) ∧ (F.EssSurj ↔ Function.Surjective f) :=
  PointedBraiding.lift_on_lines 1 1 f fun _ => rfl

-- The matrix model even permits three independent universes.
example {k G H : Type*} [Field k] [CommGroup G] [CommGroup H] (f : G →* H)
    (v : cocycles G kˣ) (w : cocycles H kˣ) (h : ∀ a, v.val.2 a a = w.val.2 (f a) (f a)) :
    ∃ (F : CatLib.TensorCategory.VecG k (AbelianThreeCocycle.associator v) ⥤
             CatLib.TensorCategory.VecG k (AbelianThreeCocycle.associator w))
      (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided),
      ∀ Y, F.essImage Y ↔ ∀ i, Y.deg i ∈ Set.range f := by
  obtain ⟨F,a,l,b,_,_,support,_⟩ := TensorCategory.VecG.pushforward_on_degrees v w f h
  exact ⟨F,a,l,b,support⟩

#print axioms PointedFusionCategory.exists_braided_of_presentation
#print axioms TensorCategory.VecG.functor_on_delta_iff
#print axioms PointedBraiding.lift_on_lines
#print axioms PointedBraiding.lift_on_simples
#print axioms PointedBraiding.exists_functor_on_units_iff
