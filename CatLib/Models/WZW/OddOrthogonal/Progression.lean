/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:44:08 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.SineBlocks

/-! # The sign of the root products in the orthogonal progression -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n t b l : ℕ}

namespace Progression

local notation "a" => 4*t+1
local notation "k" => 4*l+1
local notation "r" => rank l t


def image (l t m : ℕ) : ℝ := (-1)^m * sin (π*((4*l+1:ℕ)*(m:ℝ))/ (8*rank l t))

theorem apply_sine (hn : 2 ≤ (r)) (σ : ℂ ≃+* ℂ)
    (h : onRoots σ (r) ((k)+8*(r))) (m : ℕ) :
    σ (sine (r) m) = (image l t m : ℂ) := by
  rw [substitute hn σ (by omega) h m]
  apply congrArg Complex.ofReal
  unfold sine image
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    show π*((↑(k)+8*↑(r))*m)/(8*↑(r)) = π*(↑(k)*m)/(8*↑(r)) + m*π by
      field_simp,sin_add_nat_mul_pi]

theorem strip_sign {m d : ℕ} (lo : d*(8*(r)) < (k)*m) (hi : (k)*m < (d+1)*(8*(r))) :
    0 < (-1:ℝ)^(d+m) * image l t m := by
  have e := zone lo hi
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at e
  rwa [image,pow_add,mul_assoc,← mul_assoc ((-1:ℝ)^m),← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem paired {m d : ℕ} (lo : d*(8*(r)) < (k)*m) (hi : (k)*(m+2) < (d+1)*(8*(r))) :
    0 < image l t m * image l t (m+2) := by
  have u : (k)*m ≤ (k)*(m+2) := Nat.mul_le_mul_left _ (by omega)
  have v := mul_pos (strip_sign lo (u.trans_lt hi)) (strip_sign (lo.trans_le u) hi)
  rwa [mul_mul_mul_comm,← add_assoc,pow_add _ (d+m),neg_sq,one_pow,mul_one,
    ← pow_two,← pow_mul,mul_comm _ 2,pow_mul,neg_sq,one_pow,one_pow,one_mul] at v

theorem window {j c : ℕ} (small : 4*(j/(a)) < (k)*c) (e : c ≤ 2) :
    0 < image l t (4*j+c) * image l t (4*j+c+2) := by
  have u := Nat.div_mul_le_self j (a)
  have v := Nat.lt_mul_div_succ j (by omega : 0 < (a))
  let d := j/(a)
  have fst : d*(a) ≤ j := u
  have snd : j+1 ≤ (a)*(d+1) := v
  have eq := congrArg (d * ·) (twice l t)
  change 4*d < (k)*c at small
  refine paired (d:=d) ?_ ?_
  · nlinarith [Nat.mul_le_mul_left (k) fst]
  nlinarith [Nat.mul_le_mul_left (k) snd,Nat.mul_le_mul_left (k) e,twice l t]

theorem long (i : Fin (rank l t)) :
    0 < ∏ j ∈ range (2*((r)-1-i.val)), image l t (2*(j+1)) := by
  refine paired_product _ _ ?_
  intro j hj
  have d : j/(a) ≤ 2*l := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have := half l t
    have : j < rank l t := by omega
    nlinarith
  rw [show 2*(2*j+1) = 4*j+2 by omega,show 2*(2*j+1+1) = 4*j+2+2 by omega]
  exact window (by omega) (by decide)

theorem short (even : Even l) :
    (∏ j ∈ range (r), image l t (2*j+1)) < 0 := by
  let m := (a)*l+t
  have len : (r) = 2*m+1 := by unfold m rank; ring
  rw [show range (r) = range (2*m+1) from congrArg range len,prod_range_succ]
  apply mul_neg_of_pos_of_neg
  · refine paired_product _ _ ?_
    intro j hj
    have d : j/(a) ≤ l := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      unfold m at hj
      nlinarith
    rw [show 2*(2*j)+1 = 4*j+1 by omega,show 2*(2*j+1)+1 = 4*j+1+2 by omega]
    exact window (by omega) (by decide)
  have h := strip_sign (l:=l) (t:=t) (d:=l) (m:=2*(2*m)+1)
    (by nlinarith [show 2*l+1 ≤ (r) by unfold rank; omega])
    (by nlinarith)
  rw [pow_add,even.neg_one_pow,one_mul,pow_succ,pow_mul,neg_sq,one_pow,one_pow,
    one_mul,neg_one_mul,neg_pos] at h
  exact h

end Progression
end CatLib.WZW.TypeB
