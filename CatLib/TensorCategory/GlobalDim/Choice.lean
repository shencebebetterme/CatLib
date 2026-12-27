/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:13:29 +08:00
-/
module

public import CatLib.TensorCategory.GlobalDimSpherical

/-! # Independence of the right duals in the global dimension

Evaluate each squared norm with the same two exact pairings for both
choices of duals. No choice of pivotal structure is needed. -/

public section
namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]

/-- Changing the right duals does not change the global dimension. -/
theorem globalDim_eq_of_rightRigid (R S : RightRigidCategory C) :
    @globalDim k _ C _ _ _ _ R = @globalDim k _ C _ _ _ _ S := by
  rw [globalDim_eq_finsum, globalDim_eq_finsum]
  apply finsum_congr
  intro a
  let := R
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k a.rep
  let Y := (a.repᘁ : C)
  let : ExactPairing Y a.rep := exactPairingCongrRight ψ
  have sc := AdmitsTensor.unit_scalars (k := k) (C := C)
  have left := (endScalar_smul_id_eq sc (Pivotal.leftTrace a.rep Y (𝟙 a.rep))).symm
  have right := (endScalar_smul_id_eq sc (Pivotal.rightTrace a.rep Y (𝟙 a.rep))).symm
  exact (squaredNorm_eq_mul_of_exactPairing k a.rep Y left right).trans
    (@squaredNorm_eq_mul_of_exactPairing k _ _ C _ _ _ _ S _ a.rep _ Y _ _ _ _ left right).symm

end CatLib.TensorCategory
