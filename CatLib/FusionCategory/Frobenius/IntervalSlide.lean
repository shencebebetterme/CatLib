/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:26:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskCentral
import Mathlib.Tactic.Group

/-! # Sliding an external strand past a winding

Number the strands from the right. The parameter i is the first index
of the interval and the length counts strands, including those past
which a single strand winds when forming a full twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type*} [Group G] (s : ℕ → G) {N : ℕ}

structure Artin (N : ℕ) : Prop where
  far : ∀ i j, i+1 < j → j+1 < N → Commute (s i) (s j)
  near : ∀ i, i+2 < N → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)

/-- Wind strand i around its n neighbors. -/
def wind (i : ℕ) : ℕ → G
  | 0 => 1
  | n+1 => s i * wind (i+1) n * s i

/-- Products ordered by increasing index. -/
def run (i : ℕ) : ℕ → G
  | 0 => 1
  | n+1 => s i * run (i+1) n

def twist (i : ℕ) : ℕ → G
  | 0 => 1
  | n+1 => twist (i+1) n * wind s i n

variable {s} (H : Artin s N)
include H

theorem far_wind (p i n : ℕ) (hp : p+1 < i) (hn : i+n < N) :
    Commute (s p) (wind s i n) := by
  induction n generalizing i with
  | zero => rw [wind]; exact Commute.one_right _
  | succ n ih =>
    have h := H.far p i hp (by omega)
    rw [wind]
    exact (h.mul_right (ih _ (by omega) (by omega))).mul_right h

theorem far_run (p i n : ℕ) (hp : p+1 < i) (hn : i+n < N) :
    Commute (s p) (run s i n) := by
  induction n generalizing i with
  | zero => rw [run]; exact Commute.one_right _
  | succ n ih =>
    rw [run]
    exact (H.far p i hp (by omega)).mul_right (ih _ (by omega) (by omega))

omit H in
private theorem cross (a b : G) (h : a*b*a = b*a*b) :
    a⁻¹*b*a = b*a*b⁻¹ := by
  apply mul_left_cancel (a := a)
  rw [← mul_assoc,mul_inv_cancel_left,← mul_assoc,← mul_assoc,h,mul_inv_cancel_right]

omit H in
private theorem step (a b c d e : G) (hab : a*b*a = b*a*b)
    (hc : Commute a c) (hd : Commute a d)
    (hh : b⁻¹*c*b = d*e*d⁻¹) :
    a⁻¹*(b*c*b)*a = b*d*(a*e*a)*(b*d)⁻¹ := by
  calc
    _ = (a⁻¹*b*a)*c*(a⁻¹*b*a) := by
      rw [mul_assoc (a⁻¹*b) a c,hc.eq]
      group
    _ = (b*a*b⁻¹)*c*(b*a*b⁻¹) := by rw [cross a b hab]
    _ = b*a*(b⁻¹*c*b)*a*b⁻¹ := by simp only [mul_assoc]
    _ = b*d*(a*e*a)*(b*d)⁻¹ := by
      rw [hh,mul_inv_rev]
      simp only [mul_assoc]
      rw [← mul_assoc a d,hd.eq,mul_assoc d a,← mul_assoc d⁻¹ a,hd.inv_right.symm.eq,mul_assoc]

/-- Move one stationary strand through an entire winding. -/
theorem slide (i n : ℕ) (hn : i+n+1 < N) :
    (s i)⁻¹ * wind s (i+1) n * s i =
      run s (i+1) n * wind s i n * (run s (i+1) n)⁻¹ := by
  induction n generalizing i with
  | zero => simp [wind,run]
  | succ n ih =>
    rw [wind,wind,run]
    exact step _ _ _ _ _ (H.near i (by omega))
      (far_wind H _ _ _ (by omega) (by omega))
      (far_run H _ _ _ (by omega) (by omega)) (ih _ (by omega))

end CatLib.Frobenius.Disk.Intervals
