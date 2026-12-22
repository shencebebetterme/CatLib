/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:10:48 +08:00
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Replacing an idempotent by a projection with the same left ideal -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For a row module the range projection q satisfies pq = p and qp = q. -/
theorem row_projection (p : A) (h : p * p = p) :
    ∃ q : A, star q = q ∧ p * q = p ∧ q * p = q := by
  let s := p + star p - 1
  have hs : star p * star p = star p := by rw [← star_mul,h]
  have self : star s = s := by simp [s,add_comm]
  have sq : s^2 = 1 + star (p - star p) * (p - star p) := by
    rw [star_sub,star_star]
    unfold s
    rw [pow_two]
    simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,h,hs]
    abel
  have pos : 1 ≤ s^2 := by rw [sq]; exact le_add_of_nonneg_right (star_mul_self_nonneg _)
  have u : IsUnit s := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (CStarAlgebra.isUnit_of_le 1 pos)
  let q := (↑(u.unit⁻¹) : A) * p
  have e : s * q = p := by
    rw [show s * q = (u.unit : A) * ((↑(u.unit⁻¹) : A) * p) from rfl,Units.mul_inv_cancel_left]
  have ps : s * p = star p * s := by
    simp only [s,sub_mul,add_mul,h,one_mul,mul_sub,mul_add,hs,mul_one]
    abel
  have right : p * q = p := by
    apply u.mul_right_inj.mp
    rw [← mul_assoc,ps,mul_assoc,e]
    simp only [s,mul_sub,mul_add,hs,mul_one,add_sub_cancel_right]
  refine ⟨q,?_,right,?_⟩
  · have z := congrArg star e
    rw [star_mul,self] at z
    apply u.mul_right_inj.mp
    apply u.mul_left_inj.mp
    rw [mul_assoc,z,e]
    simp only [s,sub_mul,add_mul,h,one_mul,mul_sub,mul_add,hs,mul_one]
    abel
  · apply u.mul_right_inj.mp
    rw [← mul_assoc,e,h]

end CatLib.Subfactor
