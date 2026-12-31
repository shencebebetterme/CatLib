/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:05:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActiveProjection
public import CatLib.FusionCategory.Frobenius.PacketChart

/-! # Deleting strands from a braid moving one strand to the left -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

variable (p : Mask n m)

theorem run_out (h : i+l < n) (a : j ≤ i ∨ i+l < j) :
    (p.act (Intervals.run (strand n) i l)).count j = p.count j := by
  induction l generalizing i with
  | zero => rw [Intervals.run,p.act_one]
  | succ l ih =>
    rw [Intervals.run,p.act_mul,Mask.swap_count _ (by omega) (by omega),ih (by omega) (by omega)]

theorem run_front (h : i+l < n) :
    (p.act (Intervals.run (strand n) i l)).bit i = p.bit (i+l) := by
  induction l generalizing i with
  | zero => rw [Intervals.run,p.act_one,Nat.add_zero]
  | succ l ih =>
    rw [Intervals.run,p.act_mul,Mask.swap_left _ (by omega),ih (by omega)]
    congr 1
    omega

theorem run_away (h : i+l < n) (a : j < i) :
    (p.act (Intervals.run (strand n) i l)).bit j = p.bit j := by
  induction l generalizing i with
  | zero => rw [Intervals.run,p.act_one]
  | succ l ih =>
    rw [Intervals.run,p.act_mul,Mask.swap_other _ (by omega) (by omega) (by omega),
      ih (by omega) (by omega)]

theorem cut_run (h : i+l < n) :
    p.cut (Intervals.run (strand n) i l) = if p.bit (i+l) = 1 then
      Intervals.run (strand m) (p.count i) (p.count (i+l)-p.count i) else 1 := by
  induction l generalizing i with
  | zero => simp [Intervals.run]
  | succ l ih =>
    rw [Intervals.run,p.cut_mul,Mask.cut_strand _ (by omega),Mask.move,
      run_out p (by omega) (by omega),run_away p (by omega) (by omega),
      run_front p (by omega),ih (by omega),show i+1+l=i+(l+1) by omega]
    have q := p.mono (show i+1 ≤ i+(l+1) by omega)
    rcases p.small i with e|e
    · simp only [Mask.cross,e,p.next,zero_ne_one,false_and,ite_false,add_zero,one_mul]
    rw [p.next] at q ⊢
    rw [e] at q ⊢
    have a : p.count (i+(l+1)) - p.count i = p.count (i+(l+1)) - (p.count i+1) + 1 := by
      omega
    rw [a,Intervals.run]
    simp only [Mask.cross,true_and]
    split <;> simp_all

end CatLib.Frobenius.Growth.Association.Blocks
