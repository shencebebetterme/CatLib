/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:31:44 +08:00
-/
import CatLib.FusionCategory.Center.RelativeAdjunction

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (D : ClosedSimpleClasses k C)

example (V : C) : Retract (relativeInductionObj k D V)
    ((RelativeCenter.restrict D.property.ι).obj (centralInductionObj k V)) :=
  relativeInductionRetract k D V

example (X : RelativeCenter D.property.ι) (V : C) :
    (X.1 ⟶ V) ≃ (X ⟶ relativeInductionObj k D V) := relativeInductionHomEquiv X

example : (RelativeCenter.forget D.property.ι) ⊣ (relativeInductionAdjunction D).1 :=
  (relativeInductionAdjunction D).2

example (V : C) : fusionFPDim k (relativeInductionObj k D V).1 = D.fpDim * fusionFPDim k V :=
  fpDim_relativeInductionObj k D V

#print axioms CatLib.FusionCenter.relativeInductionRetract
#print axioms CatLib.FusionCenter.relativeInductionAdjunction
#print axioms CatLib.FusionCenter.fpDim_relativeInductionObj
