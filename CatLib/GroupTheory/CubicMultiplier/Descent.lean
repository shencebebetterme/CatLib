/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:00:03 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Splitting

/-! # No cubic multiplier obstruction for the finite modular groups -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup Matrix CongruenceProjection
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

universe u

/-- In a central extension of SL₂(ℤ/N) with a 3-divisible kernel,
the kernel intersects the derived group in a group without 3-torsion. -/
theorem trivial {n : ℕ} [nn : NeZero n] {E : Type u} [Group E]
    (f : E →* SL(2,ZMod n)) (sur : Function.Surjective f)
    (cent : ∀ z, f z = 1 → z ∈ center E) (root : Rooted f)
    (z : E) (hd : z ∈ _root_.commutator E) (hk : f z = 1) (hz : z^3 = 1) : z = 1 := by
  revert nn
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    intro nn
    by_cases d : 9 ∣ n
    case neg => exact (good_base n d).transfer f sur cent z hd hk hz
    obtain ⟨m,rfl⟩ := (show 3 ∣ n from dvd_trans (by decide : 3 ∣ 9) d)
    have hm : 3 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp d
    have : NeZero m := ⟨fun e => nn.out (by rw [e,mul_zero])⟩
    obtain ⟨L,hL,im,inj⟩ := splitting hm f sur cent root
    let π := QuotientGroup.mk' L
    have sp := QuotientGroup.mk'_surjective L
    have incl : L ≤ ((down m).comp f).ker := fun x hx => im.le (mem_map_of_mem f hx)
    let g := QuotientGroup.lift L ((down m).comp f) incl
    have sg : Function.Surjective g := QuotientGroup.lift_surjective_of_surjective L _
      ((reduce_surjective (dvd_mul_left m 3)).comp sur) incl
    have repr (x : E ⧸ L) (hx : g x = 1) : ∃ y : E, f y = 1 ∧ π y = x := by
      obtain ⟨w,rfl⟩ := sp x
      obtain ⟨a,ha,ea⟩ := im.ge (show f w ∈ (down m).ker from hx)
      refine ⟨w*a⁻¹,by rw [map_mul,map_inv,ea,mul_inv_cancel],?_⟩
      rw [map_mul,map_inv,show π a = 1 from (QuotientGroup.eq_one_iff _).mpr ha,inv_one,mul_one]
    have cg (x : E ⧸ L) (hx : g x = 1) : x ∈ center (E ⧸ L) := by
      obtain ⟨y,hy,rfl⟩ := repr x hx
      apply mem_center_iff.mpr
      intro w
      obtain ⟨a,rfl⟩ := sp w
      exact (show Commute a y from mem_center_iff.mp (cent y hy) a).map π
    have rg : Rooted g := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := repr x hx
      obtain ⟨w,hw,ew⟩ := root y hy
      exact ⟨π w,show down m (f w) = 1 by rw [hw,map_one],by rw [← map_pow,ew]⟩
    have dp : π z ∈ _root_.commutator (E ⧸ L) := by
      rw [← map_commutator_of_surjective sp]
      exact mem_map_of_mem π hd
    have key := ih m (by have := NeZero.pos m; omega) g sg cg rg (π z) dp
      (show down m (f z) = 1 by rw [hk,map_one]) (by rw [← map_pow,hz,map_one])
    exact inj z ((QuotientGroup.eq_one_iff z).mp key) hk

end CatLib.CubicMultiplier
