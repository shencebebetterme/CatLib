/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:29:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalProduct
public import CatLib.FusionCategory.Frobenius.DiskLoopTwist

/-! # Reading the interval identities in the Artin group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n m l j : ℕ}

open Intervals

/-- Only indices i with i+1 < n are used in interval computations. -/
def strand (n i : ℕ) : GroupOn n :=
  if h : i+1 < n then generator n ⟨i,by omega⟩ else 1

theorem strand_artin (n : ℕ) : Artin (strand n) n where
  far i j h hj := by
    rw [strand,strand,dite_eq_left (by omega),dite_eq_left hj]
    exact separated _ _ h
  near i h := by
    rw [strand,strand,dite_eq_left (by omega),dite_eq_left h]
    exact neighboring _ _ rfl

theorem interval_twist (n i m : ℕ) (h : i+m ≤ n) :
    DiskTwist (Intervals.twist (strand n) i m) := by
  let H := strand_artin n
  have hk : 0+m ≤ n := by omega
  let q := place H 0 m hk
  have hq : DiskTwist (q (fullTwist m)) := by
    refine back_twist_aux (n-m) m n (by omega) q ?_ (.full m)
    intro k
    rw [show q (generator m k) = strand n (0+k.val) from placed H _ _ hk k,
      Nat.zero_add,strand,dite_eq_left (by omega)]
  let g := rotation n ^ i
  have eq : place H i m h = (MulAut.conj g).toMonoidHom.comp q := by
    apply PresentedGroup.ext
    intro k
    change place H i m h (generator m k) = g * q (generator m k) * g⁻¹
    rw [placed H i m h,show q (generator m k) = strand n (0+k.val) from placed H _ _ hk k,
      Nat.zero_add,Nat.add_comm i k.val,strand,strand,dite_eq_left (by omega),dite_eq_left (by omega)]
    unfold g
    rw [rotation_power _ i (by simp only; omega),mul_inv_cancel_right]
  rw [← (placed H i m h).twist_map,eq]
  exact hq.conjugate g

theorem front_places (n m : ℕ) : Places (strand (n+m)) m (front n m) := by
  intro k
  rw [front_generator,Nat.add_comm m k.val,strand,dite_eq_left (by omega)]

theorem last_placed (i n m : ℕ) (h : m ≤ n) :
    front n i (lastFull m n) = Intervals.twist (strand (n+i)) i m := by
  obtain ⟨p,rfl⟩ : ∃ p, n = p+m := ⟨n-m,by omega⟩
  rw [lastFull_eq]
  suffices Places (strand (p+m+i)) i ((front (p+m) i).comp (back p m)) from this.twist_map
  intro k
  rw [MonoidHom.comp_apply,back_generator,front_places _ _]
  rfl

theorem zero_interval (n m l j : ℕ) : loopZero n m l j =
    Intervals.twist (strand (n+m+l+j)) j (l+m) := by
  rw [Nat.add_comm l m]
  exact last_placed _ _ _ (by omega)

theorem one_interval (n m l j : ℕ) : loopOne n m l j =
    Intervals.twist (strand (n+m+l+j)) (j+l) (m+n) := by
  rw [Nat.add_comm m n]
  suffices Places (strand (n+m+l+j)) (j+l) ((front (n+m+l) j).comp (front (n+m) l)) from
    this.twist_map
  intro k
  rw [MonoidHom.comp_apply,front_generator,front_places _ _]
  congr 1
  simp only
  omega

end CatLib.Frobenius.Disk
