/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:37:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSimultaneousBoundary

/-! # Changing an ordered packet by an endpoint twist or an interior chord -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

/-- A diagonal pair denotes the twist from the first endpoint, a strict
pair the twist between the indicated interior marks. -/
def cutTwist (n r : ℕ) (p x y : S) :=
  if x = y then bothEnds n r x p else bothEnds n r x y

def recut {R : Type} [Monoid R] (r : ℕ) (M : S → R) (x y i : S) : R :=
  if x = y then
    if x < i then M x * M i * (M x)^(r-1) else M i
  else if x < i ∧ i < y then M x * (M y)^(r-1) * M i * (M x)^(r-1) * M y
  else M i

variable (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r) (pq : Gap p q)
    (first : ∀ i : S, p ≤ i) {x y : S} (qx : q < x)
include ok

theorem step_power (i : S) : (D i)^r = 1 := by
  have h : Commute (T i p) (T i q) := commute_of_separated ok (by unfold Separated; grind)
  rw [packetStep,h.inv_right.mul_pow,inv_pow,both_period ok,both_period ok,inv_one,mul_one]

include hr in
theorem step_inverse (i : S) : (D i)^(r-1) = (D i)⁻¹ := by
  apply mul_right_cancel (b := D i)
  rw [← pow_succ,Nat.sub_add_cancel hr,step_power ok,inv_mul_cancel]

include hr pq first qx

theorem endpoint_recut (i : S) :
    T x p * D i * (T x p)⁻¹ = recut r D x x i := by
  rw [recut,ite_eq_left rfl]
  have a := pq.lt
  have b := first i
  by_cases h : x < i
  · have e : Commute (T x q) (D i) :=
      (commute_of_separated ok (by unfold Separated; grind)).mul_right
        (commute_of_separated ok (by unfold Separated; grind)).inv_right
    rw [ite_eq_left h,step_inverse ok hr,show T x p = D x * T x q from
      (inv_mul_cancel_right _ _).symm,mul_inv_rev,mul_assoc (D x),e.eq]
    group
  have e : Commute (T x p) (D i) :=
    (commute_of_separated ok (by unfold Separated; grind)).mul_right
      (commute_of_separated ok (by unfold Separated; grind)).inv_right
  rw [ite_eq_right h,e.eq,mul_inv_cancel_right]

theorem twist_recut (xy : x ≤ y) (i : S) :
    cutTwist n r p x y * D i * (cutTwist n r p x y)⁻¹ = recut r D x y i := by
  rcases xy.eq_or_lt with e|lt
  · subst y
    rw [cutTwist,ite_eq_left rfl]
    exact endpoint_recut ok hr pq first qx i
  rw [cutTwist,ite_eq_right lt.ne,recut,ite_eq_right lt.ne]
  have a := pq.lt
  have b := first i
  by_cases h : x < i ∧ i < y
  · rw [ite_eq_left h,step_inverse ok hr,step_inverse ok hr]
    exact crossing_motion ok (.inr (.inr (.inr ⟨a,qx,h⟩)))
  have e : Commute (T x y) (D i) :=
    (commute_of_separated ok (by unfold Separated; grind)).mul_right
      (commute_of_separated ok (by unfold Separated; grind)).inv_right
  rw [ite_eq_right h,e.eq,mul_inv_cancel_right]


end CatLib.Frobenius.External.Chord.PacketTest
