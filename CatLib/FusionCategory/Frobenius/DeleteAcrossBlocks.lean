/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:06:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeleteAcrossRun

/-! # Deleting strands from a block exchange -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

variable (p : Mask n m)

theorem roll_out (h : i+l+d ≤ n) (a : j ≤ i ∨ i+l+d ≤ j) :
    (p.act (roll (strand n) i l d)).count j = p.count j := by
  induction d with
  | zero => rw [roll,p.act_one]
  | succ d ih =>
    rw [roll,p.act_mul,run_out _ (by omega) (by omega),ih (by omega) (by omega)]

theorem roll_last (h : i+l+d ≤ n) :
    (p.act (roll (strand n) i l d)).bit (i+d+l) = p.bit (i+l+d) := by
  have e := roll_out p h (j := i+l+d+1) (by omega)
  rw [Mask.next,p.next,roll_out _ h (by omega)] at e
  rw [show i+d+l=i+l+d by omega]
  exact Nat.add_left_cancel e

theorem roll_middle (h : i+l+d ≤ n) :
    (p.act (roll (strand n) i l d)).count (i+d) + p.count (i+l) =
      p.count i + p.count (i+l+d) := by
  induction d with
  | zero => simp [roll,p.act_one]
  | succ d ih =>
    rw [roll,p.act_mul,← Nat.add_assoc,← Nat.add_assoc (i+l),Mask.next,
      run_out _ (by omega) (by omega),run_front _ (by omega),
      roll_last _ (by omega),p.next (i+l+d)]
    have := ih (by omega)
    omega

theorem cut_roll (h : i+l+d ≤ n) :
    p.cut (roll (strand n) i l d) = roll (strand m) (p.count i)
      (p.count (i+l)-p.count i) (p.count (i+l+d)-p.count (i+l)) := by
  induction d with
  | zero => simp [roll]
  | succ d ih =>
    let q := p.act (roll (strand n) i l d)
    have m := roll_middle p (i := i) (l := l) (d := d) (by omega)
    have t := p.mono (show i ≤ i+l by omega)
    have w := p.mono (show i+l ≤ i+l+d by omega)
    have u : q.count (i+d) = p.count i + (p.count (i+l+d)-p.count (i+l)) := by
      unfold q; omega
    have v : q.count (i+d+l) - q.count (i+d) = p.count (i+l) - p.count i := by
      unfold q
      rw [roll_out _ (by omega) (by omega),show i+d+l=i+l+d by omega]
      omega
    rw [roll,p.cut_mul,cut_run _ (by omega),roll_last _ (by omega),v,u,ih (by omega),
      ← Nat.add_assoc (i+l),p.next (i+l+d)]
    rcases p.small (i+l+d) with e|e
    · simp [e]
    have a : p.count (i+l+d) + 1 - p.count (i+l) = p.count (i+l+d) - p.count (i+l) + 1 := by
      omega
    rw [e,ite_eq_left rfl,a,roll]

theorem cut_swap (h : i+l+d ≤ n)
    (a : p.count i = j) (b : p.count (i+l) = j+1) (c : p.count (i+l+d) = j+2) :
    p.cut (roll (strand n) i l d) = strand m j := by
  rw [cut_roll p h,a,b,c,show j+1-j=1 by omega,show j+2-(j+1)=1 by omega]
  simp [roll,Intervals.run]

end CatLib.Frobenius.Growth.Association.Blocks
