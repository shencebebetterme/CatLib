/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.EndCrossing
public import CatLib.FusionCategory.Center.EndTensor
public import CatLib.Classification.RankTwo.Center.EndLift
public import CatLib.FusionCategory.Center.EndAdjunction
public import CatLib.FusionCategory.Center.EndHalfBraiding

@[expose] public section
noncomputable section
open CatLib CategoryTheory CategoryTheory.MonoidalCategory

namespace CatLib.RankTwo

export CatLib.FusionCenter
  (endEvaluation_detects endCrossing_evaluation centralInductionObj inductionAdjunction
   inductionComparison_isIso)

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]

/-- In rank two the underlying object of induction is V ⊞ ((X ⊗ V) ⊗ X). -/
def Presentation.underlyingInductionIso (P : Presentation k C) {I : C ⥤ Center C}
    (adj : Center.forget C ⊣ I) (V : C) : (I.obj V).1 ≅ P.kernelObj V := by
  let := inductionComparison_isIso k adj V
  exact P.inductionIsoOfComparison k adj V

end CatLib.RankTwo
