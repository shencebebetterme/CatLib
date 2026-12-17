/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:52:16 +08:00
-/
import CatLib.TensorCategory.Center.CanonicalComparison
import CatLib.TensorCategory.Center.InductionDimension

open CategoryTheory MonoidalCategory CatLib MonoidalLeftAction
open scoped MonoidalLeftAction

noncomputable section
variable (k : Type*) [Field k]

section
variable {E C : Type*} [Category* E] [FiniteMultitensorCategory k E]
    [Category* C] [FiniteMultitensorCategory k C] [MonoidalLeftAction E C]
    [LinearModuleCategory E C k] (ex : IsExactModuleAction E C)
    {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)
    {A : E} (a : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
    (e : DualModuleCategory E C k ≌ Center C)
    (u : e.functor ⋙ Center.forget C ≅ actionRight (DualModuleCategory E C k) (𝟙_ C))

include ex adj a u in
example : Nonempty ((I.obj (𝟙_ C)).1 ≅ (ᘁA : E) ⊙ₗ (𝟙_ C)) :=
  ⟨CentralEnd.inductionUnitIsoOfDual k ex adj a e u⟩
end

variable {C : Type*} [Category* C] [FiniteTensorCategory k C] [IsAlgClosed k]
    {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)
open FiniteTensorCategory

include adj in
example (V : C) : fpDim k (I.obj V).1 = globalFPDim k C * fpDim k V :=
  CentralEnd.fpDim_induction_underlying k adj V

#print axioms DualModuleCategory.reverseInternalHomComparison
#print axioms CentralEnd.inductionUnitIso
#print axioms CentralEnd.finrank_hom_induction
#print axioms CentralEnd.fpDim_induction
#print axioms CentralEnd.fpDim_induction_unit
