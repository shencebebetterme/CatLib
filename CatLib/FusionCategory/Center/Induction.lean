module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.EndCrossing
public import CatLib.FusionCategory.Center.EndAdjunction

/-! # Central induction and its adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.MonoidalCategory

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- After tensoring on the left, evaluation still distinguishes maps into the end. -/
theorem endEvaluation_detects (V : C) : DetectsTensorEnd (endEvaluation k V) := by
  intro A T f g h
  apply (leftEndEquiv k A T V).injective
  ext X
  simpa only [leftEndEquiv_app] using h X

/-- The tensor isomorphism of the end satisfies its defining evaluation equation. -/
theorem endCrossing_evaluation (V : C) :
    CrossingEvaluation (endEvaluation k V) (fun T => endCrossingIso k T V) := by
  intro T U
  have h := congrArg (fun a : tensorLeft (inductionEnd V ⊗ T) ⟶ tensorRight V ⋙ tensorLeft T => a.app U)
    (endCrossingIso_spec k T V)
  simpa only [leftEndEquiv_app, rightEndEquiv_app, id_whiskerRight, Category.id_comp] using h

/-- ENO's direct sum of conjugates equipped with its canonical half-braiding. -/
def centralInductionObj (V : C) : Center C :=
  ⟨inductionEnd V, halfBraidingOfEvaluation _ _ (endEvaluation_detects k V) (endCrossing_evaluation k V)⟩

/-- Central forgetting has the direct sum of conjugates as the object of its right adjoint. -/
def inductionAdjunction : Σ I : C ⥤ Center C, Center.forget C ⊣ I :=
  centralInductionAdjunction k (fun V => (centralInductionObj k V).2) (endEvaluation_detects k)
    (endCrossing_evaluation k)

/-- The counit of any central right adjoint identifies its underlying object with
the induction end, without any prior semisimplicity assumption on the center. -/
theorem inductionComparison_isIso {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (V : C) :
    IsIso (inductionComparison k adj V) :=
  isIso_inductionComparison k (centralInductionObj k V).2 (endEvaluation_detects k V)
    (endCrossing_evaluation k V) adj

end CatLib.FusionCenter

namespace CatLib.FusionCategory

open CategoryTheory

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]

/-- The right adjoint to central forgetting, constructed by summing conjugates
over the finite set of simple isomorphism classes. -/
def centralInduction : C ⥤ Center C := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  letI := Fintype.ofFinite (SimpleClass C)
  exact (FusionCenter.inductionAdjunction (C := C) k).1

/-- The counit exhibits central induction as the right adjoint of forgetting the half-braiding. -/
def centralInductionAdjunction : Center.forget C ⊣ centralInduction k C := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  letI := Fintype.ofFinite (SimpleClass C)
  exact (FusionCenter.inductionAdjunction (C := C) k).2

end CatLib.FusionCategory
