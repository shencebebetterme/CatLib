/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:50:57 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Trivalent

/-! # The cubic and fifth-power constraints determine both coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Parameter
variable (p : Parameter)

theorem b_sq : p.b^2 = 3*p.b + 1 := by
  unfold b
  linear_combination p.sq

private theorem fifth_factor :
    5*p.b - 10*p.b^2 + 5*p.b^4 - p.b^5 = 31*p.b + 7 := by
  linear_combination (-p.b^3 + 2*p.b^2 + 5*p.b + 7) * p.b_sq

private theorem fifth_ne : 31*p.b + 7 ≠ 0 := by
  intro h
  have k : p.b = -7/31 := by linear_combination h/31
  have r := p.b_sq
  rw [k] at r
  norm_num at r

/-- At a cube root of unity these two conjugate linear forms cannot have
equal fifth powers unless the root is trivial. -/
theorem fifth_injective {s : ℂ} (hs : s^3 = 1)
    (eq : (1 + p.b*s)^5 = (1 + p.b*s^2)^5) : s = 1 := by
  have h (n : ℕ) : s^(n+3) = s^n := by rw [pow_add,hs,mul_one]
  have f : (1 + p.b*s)^5 - (1 + p.b*s^2)^5 =
      (5*p.b - 10*p.b^2 + 5*p.b^4 - p.b^5) * (s-s^2) := by
    ring_nf
    rw [show s^10 = s^7 from h 7,show s^8 = s^5 from h 5,show s^7 = s^4 from h 4,
      show s^6 = s^3 from h 3,show s^5 = s^2 from h 2,show s^4 = s^1 from h 1,hs,pow_one]
    ring
  rw [p.fifth_factor,eq,sub_self,eq_comm] at f
  have q : s = s^2 := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left p.fifth_ne)
  linear_combination (1 + s) * q + hs

end Parameter

namespace Cells.Coordinates
variable {p : Parameter} {M : Cells p} {t s : ℂ} (H : Coordinates M t s)
include H

theorem relation : s * (t^4 * (1 + p.b*s) - 1) = p.b := by
  have r : M.S 3 1 3 3 * M.S 1 3 3 3 + M.S 3 2 3 3 * M.S 2 3 3 3 +
      M.S 3 3 3 3 * M.S 3 3 3 3 = p.c * p.c := M.square3333
  rw [H.s3133,H.loop,H.s3233,H.s2333,H.center] at r
  field_simp [H.ne,p.b_ne] at r
  have m : (2*p.c - 1) * t^4 * p.weight s^2 - p.c * (1+t^4)*p.weight s +
      p.c * (1-2*p.b) = 0 := by
    have ac : p.a + 2 = p.c := rfl
    linear_combination r - p.c * p.b * ac
      - t^4 * p.weight s^2 * p.b_eq
  have f : (1-2*p.b)*(2*p.c-1)-p.c = -p.c*p.b^2 := by
    rw [p.b_eq]
    linear_combination (p.c - 1) * p.c_sq
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 p.c_ne) p.b_ne)
  linear_combination (2*p.c-1) * m - p.c * f -
    (t^4*((2*p.c-1)*p.weight s + p.c*(1+p.b*s)) - p.c*(1+t^4)) * p.weight_eq s

theorem determined (hs : s^3 = 1) (ht : t^10 = 1) : t^2 = 1 ∧ s = 1 := by
  have r : t^4 * (1+p.b*s) = 1+p.b*s^2 := by
    linear_combination s^2 * H.relation - (t^4 * (1+p.b*s) - 1) * hs
  have e := p.fifth_injective hs (by
    rw [← r,mul_pow,← pow_mul,show 4*5 = 10*2 by decide,pow_mul,ht,one_pow,one_mul])
  rw [e,mul_one,one_pow,mul_one] at r
  have u : t^4 = 1 := by
    have q : 1 + p.b ≠ 0 := by rw [p.b_eq,add_sub_cancel]; exact p.c_ne
    apply mul_right_cancel₀ q
    simpa using r
  refine ⟨?_,e⟩
  simpa only [pow_add,pow_mul,u,one_pow,one_mul] using (show t^(4*2+2) = 1 from ht)

end Cells.Coordinates

end CatLib.RankFour.HaagerupH1
