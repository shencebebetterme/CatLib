/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:33:58 +08:00
-/
import CatLib.FusionCategory.Pointed.PreMetricIdentification

noncomputable section
open CategoryTheory CatLib CatLib.AbelianThreeCocycle

universe u

example (k : Type u) [Field k] [IsAlgClosed k] :
    PointedBraidedFusion k ≌ PreMetricGroup k := PointedBraidedFusion.classification k

-- The degree homomorphism may collapse every degree.
example (k : Type) [Field k] (G : Type) [CommGroup G] [Finite G] :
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
