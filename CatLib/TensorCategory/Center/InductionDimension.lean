/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:46:01 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Center.InductionWeight
public import CatLib.TensorCategory.Center.DimensionRatio

/-! # The dimension of the canonical algebra of the center (EGNO 7.16.5(ii)) -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd

open CategoryTheory MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C]
    [IsAlgClosed k] [FiniteTensorCategory k C] {I : C ⥤ Center C}
    (adj : Center.forget C ⊣ I)

include adj in
/-- Induction multiplies the dimension of any object by the global dimension. -/
theorem fpDim_induction (V : C) :
    letI := finiteTensor k C
    fpDim k (I.obj V) = globalFPDim k C * fpDim k V := by
  let := finiteTensor k C
  exact (fpDim_underlying k (I.obj V)).symm.trans (fpDim_induction_underlying k adj V)

include adj in
/-- EGNO 7.16.5(ii), with no restriction on characteristic or semisimplicity. -/
theorem fpDim_induction_unit :
    letI := finiteTensor k C
    fpDim k (I.obj (𝟙_ C)) = globalFPDim k C := by
  let := finiteTensor k C
  rw [fpDim_induction k adj, fpDim_unit, mul_one]

end CatLib.CentralEnd
