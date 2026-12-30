/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:58:56 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Pointed.GroupSubcategory
public import CatLib.TensorCategory.RegularImageConsequences

/-! # Right adjoints of dominant tensor functors on fusion categories

These are the fusion-category versions of the regular-image formula for
finite tensor categories. They use the same dimension functions as the
module dimension and condensation formulas.
-/

public section
namespace CatLib.IsDominant
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]
  {F : C ⥤ D} [F.Additive] [F.Monoidal] [F.Linear k] {R : D ⥤ C}
  (dom : IsDominant F) (a : F ⊣ R)

include dom a

/-- The right adjoint scales every FP dimension by the same index. -/
theorem fusionFPDim_rightAdjoint (Y : D) :
    fusionFPDim k (R.obj Y) = fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k *
      fusionFPDim k Y := by
  let := isTensorFunctor_of_fusion k F
  have e := (IsTensorFunctor.toQuasiTensorStructure k F).rightAdjointDimension k dom a Y
  rw [finiteTensorFPDim_eq_fusionFPDim k, finiteTensorFPDim_eq_fusionFPDim k,
    finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k, finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k] at e
  exact e

/-- Dividing by the dimension of the induced unit recovers the target dimension. -/
theorem fusionGlobalFPDim_div_induced :
    fusionGlobalFPDim (C := C) k / fusionFPDim k (R.obj (𝟙_ D)) = fusionGlobalFPDim (C := D) k := by
  have pos := lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k C)
  rw [dom.fusionFPDim_rightAdjoint k a, fusionFPDim_unit, mul_one, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ pos.ne']

end CatLib.IsDominant
