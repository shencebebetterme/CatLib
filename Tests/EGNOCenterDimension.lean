/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:47:37 +08:00
-/
import CatLib.TensorCategory.Center.Dimension

/-! EGNO 7.16.6–7 without assuming semisimplicity or characteristic zero. -/

noncomputable section

open CategoryTheory MonoidalCategory CatLib CatLib.FiniteTensorCategory

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [FiniteTensorCategory k C]

example (I : C ⥤ Center C) (adj : Center.forget C ⊣ I) :
    letI := CentralEnd.finiteTensor k C
    fpDim k (I.obj (𝟙_ C)) = globalFPDim k (Center C) / globalFPDim k C :=
  CentralEnd.fpDim_induction_unit_ratio k adj

example :
    letI := CentralEnd.finiteTensor k C
    globalFPDim k (Center C) = globalFPDim k C ^ 2 :=
  CentralEnd.globalFPDim_center k C

example (D : Type*) [Category* D] [FiniteTensorCategory k D] (F : Center C ≌ Center D)
    [F.functor.Monoidal] [F.functor.Additive] [F.functor.Linear k] :
    globalFPDim k C = globalFPDim k D :=
  CentralEnd.globalFPDim_of_center_equivalence k F

variable (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (h : IsExactModuleAction C M)
    (hi : IsIndecomposableModuleCategory k C M)

include h hi in
example : FiniteAbelianCategory k M := hi.finiteAbelian_of_exact k h

variable [Nonempty (SimpleClass M)]

example :
    letI := DualModuleCategory.finiteTensorOfIndecomposable k h hi
    globalFPDim k C = globalFPDim k (DualModuleCategory C M k) :=
  DualModuleCategory.globalFPDim_of_exact k h hi

/-- The result also works with a previously chosen finite abelian structure. -/
example [FiniteAbelianCategory k M] :
    letI := DualModuleCategory.finiteTensorOfExact k h hi
    globalFPDim k C = globalFPDim k (DualModuleCategory C M k) :=
  DualModuleCategory.globalFPDim_of_exact k h hi

#print axioms CatLib.CentralEnd.forget_isTensorFunctor
#print axioms CatLib.CentralEnd.fpDim_underlying
#print axioms CatLib.CentralEnd.fpDim_induction_unit_ratio
#print axioms CatLib.IsIndecomposableModuleCategory.finiteAbelian_of_exact
#print axioms CatLib.isFaithfulModuleCategory_of_nonempty
#print axioms CatLib.DualModuleCategory.finiteTensorOfIndecomposable
#print axioms CatLib.FiniteTensorCategory.globalFPDim_equivalence
#print axioms CatLib.DualModuleCategory.globalFPDim_center_of_exact
#print axioms CatLib.CentralEnd.globalFPDim_center
#print axioms CatLib.CentralEnd.globalFPDim_eq_of_center_eq
#print axioms CatLib.CentralEnd.globalFPDim_of_center_equivalence
#print axioms CatLib.DualModuleCategory.globalFPDim_of_exact
