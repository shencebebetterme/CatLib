/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:59:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.RegularInertia

/-! # Isolating a coefficient in a weighted sum

The terms away from the selected place add up to less than the order of the cover. Integer division then recovers its selected coefficient exactly.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Inertia
open Finset
variable {J : Type} {S T : Finset J} {v : J} {k r : ℕ} {d X Y : J → ℕ}

theorem small_remainder (_hv : v ∈ S) (hk : 0 < k)
    (a : ∀ w ∈ S, w ≠ v → ((∑ j ∈ S, d j * r) + 1) * X w ≤ k * r) :
    (∑ w ∈ S.erase v, d w * X w) < k := by
  let b := ∑ j ∈ S, d j * r
  apply Nat.lt_of_mul_lt_mul_left (a := b+1)
  calc
    _ = ∑ w ∈ S.erase v, d w * ((b+1) * X w) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ w ∈ S.erase v, d w * (k * r) :=
      sum_le_sum fun w hw => Nat.mul_le_mul_left _ (a _ (mem_erase.mp hw).2 (mem_erase.mp hw).1)
    _ ≤ ∑ w ∈ S, d w * (k * r) :=
      sum_le_sum_of_subset (erase_subset v S)
    _ = b * k := by
      unfold b
      rw [Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hk

theorem isolate (st : S ⊆ T) (hv : v ∈ S) (hk : 0 < k) (pos : 0 < d v)
    (e : ∑ w ∈ T, d w * X w = ∑ w ∈ T, d w * Y w)
    (outside : ∀ w ∈ T, w ∉ S → X w = Y w)
    (a : ∀ w ∈ S, w ≠ v → ((∑ j ∈ S, d j * r) + 1) * X w ≤ k * r)
    (b : ∀ w ∈ S, w ≠ v → ((∑ j ∈ S, d j * r) + 1) * Y w ≤ k * r)
    {x y : ℕ} (cx : X v = k * x) (cy : Y v = k * y) : x = y := by
  have m : ∑ w ∈ T \ S, d w * X w = ∑ w ∈ T \ S, d w * Y w := by
    refine sum_congr rfl fun i hi => ?_
    rw [outside i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]
  rw [← sum_sdiff st,← sum_sdiff st (f := fun w => d w * Y w),m,add_right_inj,
    ← sum_erase_add _ _ hv,← sum_erase_add _ (fun w => d w * Y w) hv,cx,cy] at e
  have hx := small_remainder hv hk a
  have hy := small_remainder hv hk b
  rw [mul_left_comm _ k x,mul_left_comm _ k y] at e
  apply Nat.eq_of_mul_eq_mul_left pos
  have t := congrArg (· / k) e
  simpa only [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,zero_add] using t

end Inertia

end CatLib.Frobenius.External.Companion
