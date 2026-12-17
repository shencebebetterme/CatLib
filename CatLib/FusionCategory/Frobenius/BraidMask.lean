/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:48:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalArtin

/-! # Keeping a specified subset of the strands of a braid

A mask records the retained endpoints. Its prefix count sends cuts
of the original braid to cuts of the smaller one.
-/

@[expose] public section
namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

structure Mask (n k : ℕ) where
  entry : Fin n → ℕ
  le : ∀ i, entry i ≤ 1
  total : ∑ i, entry i = k

namespace Mask
variable {n k : ℕ} (p : Mask n k)

@[ext] theorem ext {p q : Mask n k} (h : ∀ i, p.entry i = q.entry i) : p = q := by
  cases p
  cases q
  congr
  exact funext h

def bit (i : ℕ) := if h : i < n then p.entry ⟨i,h⟩ else 0

def count (i : ℕ) := ∑ j : Fin n, if j.val < i then p.entry j else 0

theorem small (i : ℕ) : p.bit i = 0 ∨ p.bit i = 1 := by
  unfold bit
  split
  · rename_i h
    have := p.le ⟨i,h⟩
    omega
  exact .inl rfl

@[simp] theorem count_zero : p.count 0 = 0 := by simp [count]

@[simp] theorem count_total : p.count n = k := by simp [count,p.total]

theorem mono : Monotone p.count := by
  intro i j h
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> omega

theorem bound (i : ℕ) : p.count i ≤ k := by
  refine le_trans ?_ p.total.le
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> omega

theorem next (i : ℕ) : p.count (i+1) = p.count i + p.bit i := by
  by_cases h : i < n
  · have e : p.bit i = ∑ j : Fin n, if j = ⟨i,h⟩ then p.entry j else 0 := by
      simp [bit,h]
    rw [e,count,count,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp [bit,h,count,show ∀ j : Fin n, j.val < i from fun j => by omega,
    show ∀ j : Fin n, j.val < i+1 from fun j => by omega]

def act (g : GroupOn n) : Mask n k where
  entry i := p.entry ((endpointPerm n g).symm i)
  le _ := p.le _
  total := ((endpointPerm n g).symm.sum_comp p.entry).trans p.total

theorem act_one : p.act 1 = p := by ext; simp [act]; rfl

theorem act_mul (g h : GroupOn n) : p.act (g*h) = (p.act h).act g := by
  ext
  simp [act]; rfl

theorem act_pure {g : GroupOn n} (h : endpointPerm n g = 1) : p.act g = p := by
  ext
  simp [act,h]; rfl

theorem swap_perm (i : ℕ) (hi : i+1 < n) : endpointPerm n (strand n i) =
    Equiv.swap (⟨i,by omega⟩ : Fin n) ⟨i+1,hi⟩ := by
  rw [strand,dite_eq_left hi,endpointPerm,lift_generator,AdjacentRelations.transposition,
    dite_eq_left hi]

variable {i : ℕ} (hi : i+1 < n)
include hi

theorem swap_left : (p.act (strand n i)).bit i = p.bit (i+1) := by
  simp [bit,act,swap_perm i hi,hi,show i < n by omega]

theorem swap_right : (p.act (strand n i)).bit (i+1) = p.bit i := by
  simp [bit,act,swap_perm i hi,hi,show i < n by omega]

theorem swap_other {j : ℕ} (a : j ≠ i) (b : j ≠ i+1) :
    (p.act (strand n i)).bit j = p.bit j := by
  by_cases h : j < n
  · simp only [bit,dite_eq_left h,act,swap_perm i hi,Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (by exact fun e => a (congrArg Fin.val e))
      (by exact fun e => b (congrArg Fin.val e))]
  simp [bit,h]

theorem swap_count {j : ℕ} (hj : j ≠ i+1) :
    (p.act (strand n i)).count j = p.count j := by
  let e := Equiv.swap (⟨i,by omega⟩ : Fin n) ⟨i+1,hi⟩
  unfold count
  rw [← Equiv.sum_comp e (fun x : Fin n => if x.val < j then p.entry x else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have h : (e x).val < j ↔ x.val < j := by
    unfold e
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all only [Fin.ext_iff] <;> omega
  simp only [act,swap_perm i hi,Equiv.symm_swap]
  change (if x.val < j then p.entry (e x) else 0) = _
  simp only [h]

theorem swap_mid : (p.act (strand n i)).count (i+1) = p.count i + p.bit (i+1) := by
  rw [next,swap_count _ hi (by omega),swap_left _ hi]

end Mask
end CatLib.Frobenius.Disk
