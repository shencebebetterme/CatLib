/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:35:31 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Induction

/-! # Odd integral fusion categories through rank twelve -/

@[expose] public section
noncomputable section
namespace CatLib.OddDimension
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "v" => fusionUnitClass (C:=Center C) ℂ

open FusionCenter.Restriction

private theorem eleven {n t b : ℕ} (dt : t ∣ n) (db : b ∣ n)
    (total : n = 2*(2*t+b)+1) (modulus : ∃ q : ℕ, n = 11 + 16*q) : False := by
  obtain ⟨q,hq⟩ := modulus
  obtain ⟨g,hg⟩ := dt
  obtain ⟨f,hf⟩ := db
  have ot := (Nat.odd_mul.mp (show Odd (t*g) by rw [← hg,total]; exact ⟨_,rfl⟩)).1
  obtain ⟨w,hw⟩ := ot
  have tg : Odd g := (Nat.odd_mul.mp (show Odd (t*g) by rw [← hg,total]; exact ⟨_,rfl⟩)).2
  have bf : Odd f := (Nat.odd_mul.mp (show Odd (b*f) by rw [← hf,total]; exact ⟨_,rfl⟩)).2
  have lo : 5 ≤ g := by by_contra! a; nlinarith
  have hi : 3 ≤ f := by by_contra! a; nlinarith
  obtain ⟨x,hx⟩ := tg
  obtain ⟨y,hy⟩ := bf
  by_cases a : g = 5
  · rw [a] at hg
    have : f ≥ 11 := by by_contra! h; nlinarith
    have : 11*b ≤ n := by nlinarith
    omega
  by_cases e : f = 3
  · rw [e] at hf
    have : g ≥ 13 := by by_contra! h; nlinarith
    have : 13*t ≤ n := by nlinarith
    omega
  have la : 7*t ≤ n := by nlinarith [show 7 ≤ g by omega]
  have lb : 5*b ≤ n := by nlinarith [show 5 ≤ f by omega]
  have : q ≤ 1 := by omega
  interval_cases q <;> omega

namespace Data
variable (D : Data C)

include D in
/-- A noncommutative ring would require a dual pair of multiplicity two.
Through rank twelve there is room for at most one other nonunit pair. -/
theorem commutative (rank : Nat.card I ≤ 12) : IsMulCommutative (GrothendieckRing C) := by
  let := SimpleClass.fintype ℂ (Center C)
  by_contra bad
  obtain ⟨i,hi,rep⟩ := D.repeated bad
  have r := D.paired_rank
  have m := D.paired_mass
  rw [← sum_erase_add _ _ hi] at r m
  have two : vacuum i = 2 := by
    have lim : vacuum i ^ 2 ≤ 5 := by omega
    by_contra ne
    have : 3 ≤ vacuum i := by omega
    nlinarith
  rw [two] at r m
  let S := (pairs (Center C)).erase i
  have le : ∑ j ∈ S, vacuum j ^ 2 ≤ 1 := by unfold S; omega
  obtain ⟨q,hq⟩ := D.mass_rank
  by_cases present : ∃ j ∈ S, vacuum j ≠ 0
  · obtain ⟨j,hj,nj⟩ := present
    have one : vacuum j = 1 := by
      have a := (single_le_sum (f:=fun b => vacuum b ^ 2)
        (fun _ _ => Nat.zero_le _) hj).trans le
      by_contra ne
      have : 2 ≤ vacuum j := by omega
      nlinarith
    have z (b : L) (hb : b ∈ S) (ne : b ≠ j) : vacuum b = 0 := by
      rw [← sum_erase_add _ _ hj,one,one_pow] at le
      have t := single_le_sum (f:=fun y => vacuum y ^ 2) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨ne,hb⟩ : b ∈ S.erase j)
      nlinarith
    rw [sum_eq_single_of_mem j hj (fun b hb ne => by rw [z b hb ne,zero_pow (by decide)]),one] at r
    rw [sum_eq_single_of_mem j hj (fun b hb ne => by rw [z b hb ne,zero_mul]),one] at m
    exact eleven (D.divides i) (D.divides j) (by omega) ⟨q,by omega⟩
  push Not at present
  rw [sum_eq_zero (fun b hb => by rw [present b hb,zero_pow (by decide)])] at r
  rw [sum_eq_zero (fun b hb => by rw [present b hb,zero_mul])] at m
  obtain ⟨g,hg⟩ := D.divides i
  have : g ≥ 5 := by by_contra! a; nlinarith
  nlinarith

end Data
end CatLib.OddDimension
