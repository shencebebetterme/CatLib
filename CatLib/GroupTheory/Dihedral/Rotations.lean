/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:01:34 +08:00
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # The rotation group and complementary normal subgroups -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup
open scoped Classical
variable {n : ℕ} [NeZero n]
open scoped IsMulCommutative
local notation "D" => DihedralGroup n

variable (n) in
abbrev rotations := Subgroup.zpowers (r (1 : ZMod n))

omit [NeZero n] in
@[simp] theorem card_rotations : Nat.card (rotations n) = n := by
  rw [rotations,Nat.card_zpowers,orderOf_r_one]

@[simp] theorem mem_rotations (i : ZMod n) : r i ∈ rotations n :=
  Subgroup.mem_zpowers_iff.mpr ⟨i.val,by simp⟩

theorem rotation_iff (x : D) : x ∈ rotations n ↔ ∃ i, x = r i := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨_,r_zpow _ _⟩
  rintro ⟨i,rfl⟩
  exact mem_rotations i

theorem normal_of_le {U : Subgroup (D)} (h : U ≤ rotations n) : U.Normal := by
  constructor
  intro x hx g
  obtain ⟨i,rfl⟩ := (rotation_iff x).mp (h hx)
  cases g with
  | r j => rw [inv_r,r_mul_r,r_mul_r,show j+i + -j = i by abel]; exact hx
  | sr j =>
    rw [inv_sr,sr_mul_r,sr_mul_sr,show j-(j+i) = -i by abel]
    exact U.inv_mem hx

instance rotations_normal : (rotations n).Normal := normal_of_le le_rfl

theorem maximal (odd : Odd n) (ne : n ≠ 1) (U : Subgroup (D))
    (norm : U.Normal) (comm : IsMulCommutative U) : U ≤ rotations n := by
  intro x hx
  cases x with
  | r i => exact mem_rotations i
  | sr i =>
    exfalso
    have t : sr (i-1 + -1) ∈ U := norm.conj_mem _ hx (r 1)
    have e := congrArg Subtype.val
      (mul_comm (⟨_,hx⟩ : U) ⟨_,t⟩)
    change sr i * sr (i-1 + -1) = sr (i-1 + -1) * sr i at e
    rw [sr_mul_sr,sr_mul_sr,r.injEq] at e
    have four : (4 : ZMod n) = 0 := by
      linear_combination -e
    have d : n ∣ 2^2 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa using four
    exact ne (Nat.eq_one_of_dvd_coprimes (odd.coprime_two_right.pow_right 2) dvd_rfl d)

theorem mul_mem {U : Subgroup (D)} {i : ZMod n} (hi : r i ∈ U) (j : ZMod n) :
    r (i*j) ∈ U := by
  simpa using U.pow_mem hi j.val

theorem detects {U W : Subgroup (D)} (dis : U ⊓ W = ⊥) (top : U ⊔ W = rotations n)
    {i : ZMod n} (hi : r i ∈ U) (z : ∀ j, r j ∈ U → i*j = 0) : i = 0 := by
  have lu : U ≤ rotations n := top ▸ (show U ≤ U ⊔ W from le_sup_left)
  have lw : W ≤ rotations n := top ▸ (show W ≤ U ⊔ W from le_sup_right)
  let := normal_of_le lu
  have t : r (1 : ZMod n) ∈ U ⊔ W := top.symm ▸ mem_rotations _
  obtain ⟨a,ha,b,hb,e⟩ := Subgroup.mem_sup_of_normal_left.mp t
  obtain ⟨j,rfl⟩ := (rotation_iff _).mp (lu ha)
  obtain ⟨l,rfl⟩ := (rotation_iff _).mp (lw hb)
  have v : r (i*l) ∈ U ⊓ W := ⟨mul_mem hi _,mul_comm l i ▸ mul_mem hb i⟩
  rw [dis,Subgroup.mem_bot,one_def,r.injEq] at v
  rw [r_mul_r,r.injEq] at e
  exact (mul_one i).symm.trans (by rw [← e,mul_add,z _ ha,v,add_zero])

end CatLib.Dihedral
