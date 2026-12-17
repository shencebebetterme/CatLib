/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:56:59 +08:00
-/
module

public import CatLib.TensorCategory.Center.EndCrossing
public import CatLib.TensorCategory.Center.EndAdjunction

/-!
# Right adjoint to the forgetful functor from the center

In a rigid monoidal category the objectwise universal property of the end
suffices. In particular, this construction applies to the nonsemisimple
case of EGNO 7.13.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd

open CategoryTheory MonoidalCategory CatLib.FusionCenter

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (P : Presentation C)

set_option backward.isDefEq.respectTransparency false

/-- After tensoring on the left, evaluation still distinguishes maps into the end. -/
theorem endEvaluation_detects (V : C) : DetectsTensorEnd (P.ev V) := by
  intro A T f g h
  apply (leftEndEquiv P A T V).injective
  ext X
  simpa only [leftEndEquiv_app] using h X

/-- The tensor isomorphism of the end satisfies its defining evaluation equation. -/
theorem endCrossing_evaluation (V : C) :
    CrossingEvaluation (P.ev V) (fun T => endCrossingIso P T V) := by
  intro T U
  have h := congrArg (fun a : tensorLeft (P.obj V ⊗ T) ⟶ tensorRight V ⋙ tensorLeft T => a.app U)
    (endCrossingIso_spec P T V)
  simpa only [leftEndEquiv_app, rightEndEquiv_app, id_whiskerRight, Category.id_comp] using h

/-- The object representing the end equipped with its canonical half-braiding. -/
def centralInductionObj (V : C) : Center C :=
  ⟨P.obj V, halfBraidingOfEvaluation _ _ (endEvaluation_detects P V) (endCrossing_evaluation P V)⟩

/-- The end gives a right adjoint to the forgetful functor from the center. -/
def inductionAdjunction : Σ I : C ⥤ Center C, Center.forget C ⊣ I :=
  centralInductionAdjunction P (fun V => (centralInductionObj P V).2) (endEvaluation_detects P)
    (endCrossing_evaluation P)

/-- The counit of any central right adjoint identifies its underlying object with
the induction end, without any semisimplicity assumption. -/
theorem inductionComparison_isIso {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (V : C) :
    IsIso (inductionComparison P adj V) :=
  isIso_inductionComparison P (centralInductionObj P V).2 (endEvaluation_detects P V)
    (endCrossing_evaluation P V) adj

variable (E : C → C) (ev : ∀ V : C, tensorLeft (E V) ⟶ tensorRight V)
  (bij : ∀ V A : C, Function.Bijective (fun f : A ⟶ E V => (tensoringLeft C).map f ≫ ev V))

/-- Construct the central right adjoint directly from the universal evaluations. -/
def adjunction : Σ I : C ⥤ Center C, Center.forget C ⊣ I :=
  inductionAdjunction (ofBijective E ev bij)

/-- Central induction uses the given object of the end on the nose. -/
theorem adjunction_obj (V : C) : ((adjunction E ev bij).1.obj V).1 = E V := rfl

/-- The counit of central induction evaluates the universal family at the unit. -/
theorem adjunction_counit (V : C) :
    (adjunction E ev bij).2.counit.app V = (ρ_ (E V)).inv ≫ (ev V).app (𝟙_ C) ≫ (λ_ V).hom := by
  change (𝟙 (E V)) ≫ ((ρ_ (E V)).inv ≫ (ev V).app (𝟙_ C) ≫ (λ_ V).hom) = _
  rw [Category.id_comp]

end CatLib.CentralEnd
