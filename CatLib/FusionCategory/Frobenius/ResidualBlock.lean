/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:50:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockPass
public import CatLib.FusionCategory.Frobenius.IntervalOverlap

/-! # Moving a residual twist across a whole block

To move the missing middle block to the right, use the residual
slide. To move it to the left, split off the first winding. The
windings commute with all crossings internal to their blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

def sweep (s : ℕ → G) (i n : ℕ) : ℕ → G
  | 0 => 1
  | m+1 => sweep s (i+1) n m * run s i n

theorem sweep_succ (s : ℕ → G) (i n m : ℕ) :
    sweep s i n (m+1) = run s (i+m) n * sweep s i n m := by
  induction m generalizing i with
  | zero => simp [sweep]
  | succ m ih =>
    rw [sweep,ih,sweep,show i+1+m = i+(m+1) by omega,mul_assoc]

theorem gap_prefix (s : ℕ → G) (i l n d : ℕ) : gap s i (l+n) d =
    (pass s i n)⁻¹ * gap s (i+n) l d * pass s i n := by
  induction n generalizing i with
  | zero => simp [pass]
  | succ n ih =>
    rw [Nat.add_succ,gap_step,ih,pass,show i+1+n = i+(n+1) by omega]
    group

variable (H : Artin s N)
include H

theorem residual_right (i l m n : ℕ) (h : i+l+m+n ≤ N) :
    residual s i l m n = sweep s (i+l) n m * residual s i l 0 n * (sweep s (i+l) n m)⁻¹ := by
  induction m with
  | zero => simp [sweep]
  | succ m ih =>
    rw [residual_slide H _ _ _ _ (by omega),sweep_succ,ih (by omega)]
    group

private theorem gap_cross (i l n d : ℕ) (h : i+l+n+d < N) :
    Commute (gap s i (l+n) d) (cross s (i+1) n l) := by
  have localComm (j) (lo : i < j) (hi : j < i+(l+n)) :
      Commute (gap s i (l+n) d) (s j) :=
    (wind_local H i (l+n) j (by omega) lo (by omega)).inv_left.mul_left
      (wind_local H i (l+n+d) j (by omega) lo (by omega))
  have step (a t : ℕ) (lo : i < a) (hi : a+t ≤ i+(l+n)) :
      Commute (gap s i (l+n) d) (pass s a t) := by
    induction t generalizing a with
    | zero => rw [pass]; exact Commute.one_right _
    | succ t ih =>
      rw [pass]
      exact (ih _ (by omega) (by omega)).mul_right (localComm _ lo (by omega))
  suffices ∀ a m, i < a → a+m ≤ i+l+1 → Commute (gap s i (l+n) d) (cross s a n m) from
    this _ _ (by omega) (by omega)
  intro a m
  induction m generalizing a with
  | zero => intro _ _; rw [cross]; exact Commute.one_right _
  | succ m ih =>
    intro lo hi
    rw [cross]
    exact (step a n lo (by omega)).mul_right (ih _ (by omega) (by omega))

private theorem pass_far (i n j t : ℕ) (hi : i+n < j) (hj : j+t ≤ N) :
    Commute (pass s i n) (twist s j t) := by
  induction n generalizing i with
  | zero => rw [pass]; exact Commute.one_left _
  | succ n ih =>
    rw [pass]
    exact (ih (i+1) (by omega)).mul_left
      (restrict_twist H j t hj _ fun k _ _ => H.far _ _ (by omega) (by omega))

theorem cross_far_twist (i n m j t : ℕ) (hi : i+n+m ≤ j) (hj : j+t ≤ N) :
    Commute (cross s i n m) (twist s j t) := by
  induction m generalizing i with
  | zero => rw [cross]; exact Commute.one_left _
  | succ m ih =>
    rw [cross]
    exact (pass_far H i n j t (by omega) hj).mul_left (ih (i+1) (by omega))

theorem residual_left (i l n d : ℕ) (h : i+l+n+d ≤ N) :
    residual s i l n d =
      (cross s i n l)⁻¹ * residual s (i+n) l 0 d * cross s i n l := by
  induction l generalizing i with
  | zero => simp [cross,residual_empty]
  | succ l ih =>
    have hr (j t : ℕ) (lo : i+n < j) (hi : j+t ≤ N) := pass_far H i n j t lo hi
    have hc : Commute (pass s i n) (residual s (i+n+1) l 0 d) := by
      unfold residual
      exact (((hr _ _ (by omega) (by omega)).inv_right.mul_right
        (hr _ _ (by omega) (by omega))).mul_right
          (hr _ _ (by omega) (by omega)).inv_right).mul_right (hr _ _ (by omega) (by omega))
    have hg := gap_cross H i l n d (by omega)
    rw [residual_step H _ _ _ _ (by omega),ih (i+1) (by omega),
      show i+1+n = i+n+1 by omega,← mul_assoc,← mul_assoc,hg.inv_right.eq,
      gap_prefix, cross, residual_step H _ _ _ _ (by omega),Nat.add_zero]
    simp only [mul_inv_rev,mul_assoc]
    rw [← mul_assoc (pass s i n),hc.eq]
    group

end CatLib.Frobenius.Disk.Intervals
