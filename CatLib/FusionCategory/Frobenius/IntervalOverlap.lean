/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:28:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalTwists

/-! # Removing the overlap of two consecutive disk twists

Starting from index i the three lengths are l, m, n, with m the
overlap. After cancellation of the twists on the union and the overlap,
growing the middle block just conjugates the residual braid.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type*} [Group G] (s : ℕ → G) {N : ℕ}

def gap (i t n : ℕ) := (wind s i t)⁻¹ * wind s i (t+n)

def residual (i l m n : ℕ) :=
  (twist s i (l+m))⁻¹ * twist s i (l+m+n) *
    (twist s (i+l) (m+n))⁻¹ * twist s (i+l) m

theorem gap_step (i t n : ℕ) :
    gap s i (t+1) n = (s i)⁻¹ * gap s (i+1) t n * s i := by
  simp only [gap,Nat.succ_add,wind]
  group

theorem residual_empty (i m n : ℕ) : residual s i 0 m n = 1 := by
  simp [residual,mul_assoc]

variable {s} (H : Artin s N)
include H

theorem gap_slide (i t n : ℕ) (h : i+t+n+1 < N) :
    gap s i (t+1) n =
      run s (i+t+1) n * gap s i t n * (run s (i+t+1) n)⁻¹ := by
  induction t generalizing i with
  | zero =>
    rw [gap_step]
    simpa only [gap,wind,Nat.zero_add,Nat.add_zero,inv_one,one_mul] using slide H i n h
  | succ t ih =>
    rw [gap_step,ih (i+1) (by omega),gap_step s i t]
    rw [show i+1+t+1 = i+(t+1)+1 by omega]
    have ht := far_run H i (i+(t+1)+1) n (by omega) (by omega)
    rw [← mul_assoc (s i)⁻¹,← mul_assoc (s i)⁻¹,ht.inv_left.eq]
    simp only [mul_assoc,ht.inv_right.symm.eq]

theorem residual_step (i l m n : ℕ) (h : i+l+m+n < N) :
    residual s i (l+1) m n =
      gap s i (l+m) n * residual s (i+1) l m n := by
  have hc := wind_twist H i (l+m+n) (l+m) (by omega) (by omega)
  unfold residual gap
  rw [Nat.succ_add,Nat.succ_add,twist,twist,show i+(l+1) = i+1+l by omega,mul_inv_rev]
  rw [(wind_twist H i (l+m+n) (l+m+n) (by omega) le_rfl).symm.eq]
  simp only [mul_assoc]
  rw [← mul_assoc (twist s (i+1) (l+m))⁻¹ (wind s i (l+m+n)),← hc.inv_right.eq,mul_assoc]

theorem residual_slide (i l m n : ℕ) (h : i+l+m+n < N) :
    residual s i l (m+1) n =
      run s (i+l+m) n * residual s i l m n * (run s (i+l+m) n)⁻¹ := by
  induction l generalizing i with
  | zero => simp [residual_empty]
  | succ l ih =>
    rw [residual_step H i l (m+1) n (by omega),residual_step H i l m n (by omega),
      ih (i+1) (by omega),show l+(m+1) = l+m+1 by omega,gap_slide H i (l+m) n (by omega)]
    rw [show i+(l+m)+1 = i+(l+1)+m by omega,show i+1+l+m = i+(l+1)+m by omega]
    group

end CatLib.Frobenius.Disk.Intervals
