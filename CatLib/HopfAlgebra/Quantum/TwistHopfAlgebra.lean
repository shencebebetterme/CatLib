/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:45:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistAntipodeUnit

/-! # The Hopf algebra and universal R-matrix obtained by twisting -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBy
open TensorProduct TensorLeg QuasiBialgebra HopfAlgebra Coalgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "S" => antipode k (A := H)
local notation "Δ" => Bialgebra.comulAlgHom k H
variable {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)
local notation "U" => antipodeUnit hJ

/-- The linear map x ↦ U⁻¹ S(x) U. -/
def antipodeMap : H →ₗ[k] H :=
  (LinearMap.mulLeft k (U).inv).comp ((LinearMap.mulRight k (U).val).comp (S))

theorem contract_left_twisted (z : H ⊗[k] H) :
    contract (antipodeMap hJ) LinearMap.id z = (U).inv * leftAction (U).val z := by
  induction z with
  | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  | tmul a b => simp [antipodeMap, mul_assoc]

theorem contract_right_twisted (z : H ⊗[k] H) :
    contract LinearMap.id (antipodeMap hJ) z = rightAction (U).inv z * (U).val := by
  induction z with
  | add a b ha hb => simp only [map_add, ha, hb, add_mul]
  | tmul a b => simp [antipodeMap, mul_assoc]

theorem left_scalar (r : k) (z : H ⊗[k] H) :
    leftAction (algebraMap k H r) z = r • leftAction 1 z := by
  induction z with
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | tmul a b => simp [Algebra.algebraMap_eq_smul_one]

theorem right_scalar (r : k) (z : H ⊗[k] H) :
    rightAction (algebraMap k H r) z = r • rightAction 1 z := by
  induction z with
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | tmul a b => simp [Algebra.algebraMap_eq_smul_one]

theorem left_action_unit :
    leftAction (U).val (J⁻¹).val = (1 : H) := by
  change leftAction (leftAction 1 J.val) (J⁻¹).val = 1
  rw [← leftAction_mul, Units.mul_inv, leftAction_one]

theorem right_action_unit :
    rightAction (U).inv J.val = (1 : H) := by
  change rightAction (rightAction 1 (J⁻¹).val) J.val = 1
  rw [← rightAction_mul, Units.mul_inv, rightAction_one]

theorem left_antipode_identity (x : H) :
    contract (antipodeMap hJ) LinearMap.id ((J⁻¹).val * (Δ) x * J.val) =
      algebraMap k H (Coalgebra.counit (R := k) (A := H) x)
 := by
  rw [contract_left_twisted, leftAction_mul, leftAction_mul, left_action_unit,
      leftAction_comul, left_scalar]
  change (U).inv * (Coalgebra.counit (R := k) (A := H) x • (U).val) = _
  simp [Algebra.algebraMap_eq_smul_one]

theorem right_antipode_identity (x : H) :
    contract LinearMap.id (antipodeMap hJ) ((J⁻¹).val * (Δ) x * J.val) =
      algebraMap k H (Coalgebra.counit (R := k) (A := H) x)
 := by
  rw [contract_right_twisted, rightAction_mul, rightAction_mul, right_action_unit,
      rightAction_comul, right_scalar]
  change (Coalgebra.counit (R := k) (A := H) x • (U).inv) * (U).val = _
  simp [Algebra.algebraMap_eq_smul_one]

/-- Twisting preserves the Hopf property, even in infinite dimension. -/
@[instance_reducible] def hopfAlgebra : HopfAlgebra k (TwistedBy J) := by
  letI : Bialgebra k (TwistedBy J) := bialgebra J hJ
  refine { toBialgebra := bialgebra J hJ
           antipode := antipodeMap (H := H) hJ
           mul_antipode_rTensor_comul := LinearMap.ext (left_antipode_identity hJ)
           mul_antipode_lTensor_comul := LinearMap.ext (right_antipode_identity hJ) }

/-- Conjugation by a unit preserves bijectivity of the antipode. -/
theorem antipode_bijective (hs : HasBijectiveAntipode k H) :
    letI := hopfAlgebra hJ
    HasBijectiveAntipode k (TwistedBy J) := by
  change Function.Bijective (antipodeMap hJ)
  let e : H ≃ H := (Units.mulRight (U)).trans (Units.mulLeft (U)⁻¹)
  exact e.bijective.comp hs

end CatLib.TwistedBy
