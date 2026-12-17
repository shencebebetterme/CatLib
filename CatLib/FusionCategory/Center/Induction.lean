/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.EndCrossing
public import CatLib.FusionCategory.Center.EndAdjunction
public import CatLib.TensorCategory.Center.Adjunction

/-! # Central induction and its adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.MonoidalCategory

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsMultifusionCategory k C] [Fintype (SimpleClass C)]

/-- After tensoring on the left, evaluation still distinguishes maps into the end. -/
theorem endEvaluation_detects (V : C) : DetectsTensorEnd (endEvaluation k V) :=
  CentralEnd.endEvaluation_detects (endPresentation k) V

/-- The tensor isomorphism of the end satisfies its defining evaluation equation. -/
theorem endCrossing_evaluation (V : C) :
    CrossingEvaluation (endEvaluation k V) (fun T => endCrossingIso k T V) :=
  CentralEnd.endCrossing_evaluation (endPresentation k) V

/-- ENO's direct sum of conjugates equipped with its canonical half-braiding. -/
def centralInductionObj (V : C) : Center C :=
  CentralEnd.centralInductionObj (endPresentation k) V

/-- Central forgetting has the direct sum of conjugates as the object of its right adjoint. -/
def inductionAdjunction : Σ I : C ⥤ Center C, Center.forget C ⊣ I :=
  CentralEnd.inductionAdjunction (endPresentation k)

/-- The counit of any central right adjoint identifies its underlying object with
the induction end, without any prior semisimplicity assumption on the center. -/
theorem inductionComparison_isIso {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (V : C) :
    IsIso (inductionComparison k adj V) :=
  CentralEnd.inductionComparison_isIso (endPresentation k) adj V

end CatLib.FusionCenter

namespace CatLib.FusionCategory

open CategoryTheory

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [MultifusionCategory k C]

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
