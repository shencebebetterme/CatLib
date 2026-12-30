/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:03:42 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.VacuumProducts

/-! # The cube of rotation and the asymmetry of the cup -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
local notation "J" => S.rotation R 0
local notation "V" => S.cup R 0
local notation "W" => S.cap R 0
local notation "t" => S.cross R 0 0

variable (vac : S.cross R 0 0 ≠ 0)
include vac

theorem vacuum_units : IsUnit J ∧ IsUnit W ∧ IsUnit V := by
  have eq := congrArg Matrix.det (S.rotation_cap_cup R)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at eq
  have ne := eq.trans_ne (pow_ne_zero _ vac)
  simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul ne),
    right_ne_zero_of_mul (left_ne_zero_of_mul ne),right_ne_zero_of_mul ne⟩

theorem cap_rotation_cup : W * Jᵀ * V = t • (1 : Matrix M M k) := by
  apply (S.vacuum_units R vac).2.1.mul_left_inj.mp
  rw [mul_assoc W,mul_assoc W,S.rotation_cup_cap,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]

theorem cup_rotation_cap : V * J * W = t • (1 : Matrix M M k) := by
  apply (S.vacuum_units R vac).2.2.mul_left_inj.mp
  rw [mul_assoc V,mul_assoc V,S.rotation_cap_cup,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]

theorem rotation_cup : Jᵀ * V = V * J := by
  apply (S.vacuum_units R vac).2.1.mul_left_inj.mp
  rw [S.rotation_cup_cap,S.cup_rotation_cap R vac]

theorem rotation_cap : J * W = W * Jᵀ := by
  apply (S.vacuum_units R vac).2.2.mul_left_inj.mp
  rw [S.rotation_cap_cup,S.cap_rotation_cup R vac]

theorem cup_transpose : Vᵀ = V * J ^ 3 := by
  have units := S.vacuum_units R vac
  apply (units.1.mul units.2.1).mul_right_inj.mp
  rw [mul_assoc J,S.cap_cup_transpose,← mul_assoc (J * W),S.rotation_cap_cup,
    Matrix.mul_smul,Matrix.smul_mul,one_mul,pow_succ',pow_two]

/-- The cube of rotation is the asymmetry of the cup form.
It is involutory without any unitarity assumption. -/
theorem rotation_six : J ^ 6 = 1 := by
  have a := congrArg Matrix.transpose (S.cup_transpose R vac)
  rw [transpose_transpose,transpose_mul,transpose_pow,S.cup_transpose R vac,← mul_assoc] at a
  have c : Jᵀ ^ 3 * V = V * J ^ 3 := by
    exact ((show SemiconjBy V J Jᵀ from (S.rotation_cup R vac).symm).pow_right 3).symm
  rw [c,mul_assoc,← pow_add] at a
  exact (S.vacuum_units R vac).2.2.mul_right_inj.mp (a.symm.trans (mul_one _).symm)

theorem vacuum_trace : (V * J * Wᵀ).trace = t * (J ^ 3).trace := by
  rw [← trace_transpose,transpose_mul,transpose_transpose,transpose_mul,
    S.cup_transpose R vac,← mul_assoc,← mul_assoc,S.cap_rotation_cup R vac,
    Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul]

end CatLib.FusionMultiplicity.NearGroup
