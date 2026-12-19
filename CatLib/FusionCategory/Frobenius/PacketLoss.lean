/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:04:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRowRanks

/-! # A dimension bound for gluing constant right hand sides -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000


private theorem numerics {m w h c : ℕ} (size : 3 ≤ m)
    (le : (m-2)*h + (h+c) ≤ w)
    (up : w ≤ h+c + m*(w-((m-2)*h + (h+c)))) :
    (m*(m-1)-1)*h + (m-1)*c ≤ (m-1)*w := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le
  rw [ht,Nat.add_sub_cancel_left] at up
  rw [ht]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [show 2+a-1 = a+1 by omega,show 2+a-2 = a by omega] at *
  rw [show (2+a)*(a+1)-1 = a*a+3*a+1 by
    rw [show (2+a)*(a+1) = a*a+3*a+1+1 by ring,Nat.add_sub_cancel]]
  nlinarith only [up]

variable {S : Finset ℕ} {p q : S}
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W)
    [FiniteDimensional ℂ W]

/-- For m active motions whose differences span W, each independent
failure to glue costs at least m − 1/(m−1) dimensions beyond the
dimension of the globally realizable constant values. -/
theorem loss_bound (size : 3 ≤ (active p q).card) (top : total p q M = ⊤) :
    let m := (active p q).card
    (m*(m-1)-1) * loss M p q + (m-1) * finrank ℂ (testValues M (active p q)) ≤
      (m-1) * finrank ℂ W := by
  intro m
  let A := active p q
  let Z := deletedValues p q M
  let h := loss M p q
  let c := finrank ℂ (testValues M A)
  let d := h+c
  have zd : d = finrank ℂ Z := loss_eq M
  have sums (i : S) (hi : i ∈ A) :
      (m-2)*h + finrank ℂ (LinearMap.range (M i - 1)) ≤ finrank ℂ W :=
    rank_upper M size i hi
  apply numerics size
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by exact lt_of_lt_of_le (by decide) size)
    exact (Nat.add_le_add_left (zd.le.trans (Submodule.finrank_mono (values_in_range M size i hi))) _).trans
      (sums i hi)
  let t := finrank ℂ W - ((m-2)*h + d)
  have upper (i : S) (hi : i ∈ A) : finrank ℂ (LinearMap.range (M i - 1)) ≤ d + t := by
    have := sums i hi
    unfold t
    omega
  have ub : finrank ℂ (total p q M) ≤ d + m*t :=
    sum_rank_bound A (fun i => LinearMap.range (M i - 1)) Z d t zd.le
      (fun i hi => values_in_range M size i hi) upper
  rw [top,finrank_top] at ub
  exact ub

end CatLib.Frobenius.External.Chord.PacketTest
