/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:47:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # FP dimensions detected by the Drinfeld center

A linear tensor equivalence of Drinfeld centers forces equality of the base
FP dimensions. The center square formula and positivity suffice for this
direction, even if the equivalence carries no specified braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*}
  [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]

/-- A linear tensor equivalence `Z(C) ≌ Z(D)` determines `FPdim(C) = FPdim(D)`. -/
theorem globalFPDim_of_center_equivalence (E : Center C ≌ Center D)
    [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear k] :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let := FusionCategory.center k C
  let := FusionCategory.center k D
  have eq := fusionGlobalFPDim_equivalence k E
  rw [globalFPDim_center_of_fusion, globalFPDim_center_of_fusion] at eq
  nlinarith [fusionGlobalFPDim_nonneg (C := C) k, fusionGlobalFPDim_nonneg (C := D) k]

end CatLib.FusionCenter
