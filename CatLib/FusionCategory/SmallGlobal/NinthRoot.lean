/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:09:58 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicTwists

/-! # The ninth-root parametrization of the dimension-nine modular data -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

namespace Table
variable (T : Table r)
local notation "a" => T.A
local notation "b" => T.B
local notation "q" => T.q
local notation "t" => twistScalar ℂ r
local notation "U" => t (T.A 1)
local notation "V" => t (T.A 2)
local notation "z" => (fun i => t (T.B i))
local notation "w" => t (T.B 0)

theorem dimension_two : q 2 = w + w⁻¹ := by
  have e : q 2 = w + conj w := T.real_part 2
  rw [e,eq_inv_of_mul_eq_one_right (twist_unit (r:=r) (b 0))]

theorem ninth : w^6 + w^3 + 1 = 0 := by
  have h := T.cubic 2
  have nz := twist_ne (r:=r) (b 0)
  rw [T.dimension_two] at h
  field_simp at h
  linear_combination h

theorem primitive : IsPrimitiveRoot w 9 := by
  have hw : w^9 = 1 := by linear_combination (w^3-1)*T.ninth
  have ne : w^3 ≠ 1 := by
    intro h
    have e := T.ninth
    rw [show w^6 = (w^3)^2 by ring,h] at e
    norm_num at e
  rw [IsPrimitiveRoot.iff_orderOf]
  have dv : orderOf w ∣ 3^2 := orderOf_dvd_of_pow_eq_one hw
  obtain ⟨k,le,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dv
  by_cases l : k ≤ 1
  · exact (ne (orderOf_dvd_iff_pow_eq_one.mp (by rw [eq]; exact pow_dvd_pow 3 l :
        orderOf w ∣ 3^1))).elim
  rw [eq,show k = 2 by omega]
  norm_num

theorem first_twist : U = w^3 := by
  have h := T.step 2
  change q 0 = q 2 ^ 2 - 2 at h
  have re : q 0 = z 1 + conj (z 1) := T.real_part 0
  have nz := twist_ne (r:=r) (b 0)
  rw [re,T.dimension_two] at h
  have l : U * z 1 = w := T.ratio 0
  have pair : (z 1 - w^2) * (z 1 * w^2 - 1) = 0 := by
    field_simp at h
    linear_combination z 1 * h - w^2 * twist_unit (r:=r) (b 1)
  rcases mul_eq_zero.mp pair with e|e
  · rw [sub_eq_zero.mp e] at l
    have g : U * w = 1 := mul_right_cancel₀ nz (by linear_combination l)
    have r3 := congrArg (· ^ 3) g
    rw [mul_pow,T.ratio_cube,one_mul,one_pow] at r3
    have bad := T.ninth
    rw [show w^6 = (w^3)^2 by ring,r3] at bad
    norm_num at bad
  linear_combination w^2 * l - U * e

theorem second_twist : V = w^6 := by
  have e := T.balance_square 0
  have h : q 1 = z 2 + conj (z 2) := T.real_part 1
  change w^2 = 1 + V + z 1 * q 1 at e
  have h₂ : U * w = z 2 := T.ratio 2
  have m : U * z 1 = w := T.ratio 0
  have l : U * z 2 = z 1 := T.ratio 1
  rw [h,mul_add,show z 1 * z 2 = w^2 by rw [← h₂]; linear_combination w*m,
    show z 1 * conj (z 2) = U by rw [← l,mul_assoc,twist_unit,mul_one],T.first_twist] at e
  linear_combination -e - T.ninth

theorem twists :
    t (a 0) = 1 ∧ U = w^3 ∧ V = w^6 ∧ z 1 = w^7 ∧ z 2 = w^4 := by
  have h : U * w = z 2 := T.ratio 2
  have l : U * z 2 = z 1 := T.ratio 1
  refine ⟨by rw [T.unit,twistScalar_vacuum],T.first_twist,T.second_twist,?_,?_⟩
  · rw [← l,← h,T.first_twist]
    ring
  rw [← h,T.first_twist]
  ring

end Table
end CatLib.SmallGlobal.Cubic
