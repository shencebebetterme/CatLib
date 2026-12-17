/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:32:46 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDColumn
public import CatLib.Modular.WZW.TypeDCoweight

/-! # Integer columns in the type D weight lattice

Bounding the first coordinate by one and imposing the integral coset
forces the dominant weight to be a column. The two signed coordinate
sums bound its height and distinguish the top columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => D n hn
local notation "E" => exterior hn hk
local notation "K" => column hn hk
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false

theorem first_column (r : ℕ) (hr : r ≤ n) (s : Bool) :
    first n ((K) r s).degree = if r = 0 then 0 else 2 := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have he : ((K) n s).degree = Pi.single (spinNode hn s) 2 := by
      ext i
      simp [Weight.degree,column_top,Pi.single_apply]
    rw [he,ite_eq_right (by omega)]
    simp [first,row,Pi.single_apply]
    simp [firstEntry,spinNode]
    split_ifs <;> omega
  rw [column_lt hn hk h,first_exterior hn hk r h.le]

theorem boxes_column (u : Bool) (r : ℕ) (hr : r ≤ n) (s : Bool) :
    boxes n u ((K) r s).degree = if r = n ∧ u ≠ s then 2*(r : ℤ)-4 else 2*(r : ℤ) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have he : ((K) n s).degree = Pi.single (spinNode hn s) 2 := by
      ext i
      simp [Weight.degree,column_top,Pi.single_apply]
    rw [he]
    simp [boxes,row,Pi.single_apply]
    cases s <;> cases u <;> simp [boxEntry,spinNode] <;>
      split_ifs <;> omega
  rw [column_lt hn hk h,boxes_exterior hn hk u r h.le]
  simp [h.ne]

def Region (r : ℕ) (d : Fin n → ℤ) : Prop :=
  first n d ≤ 2 ∧ (first n d : ZMod 2) = 0 ∧ ∀ u, boxes n u d ≤ 2*(r : ℤ)

theorem column_region (r : ℕ) (hr : r ≤ n) (s : Bool) : Region r ((K) r s).degree := by
  rw [Region,first_column hn hk r hr]
  refine ⟨by split <;> omega, by split <;> decide, fun u => ?_⟩
  rw [boxes_column hn hk u r hr]
  split <;> omega

theorem first_pos (i : Fin n) : 1 ≤ firstEntry i := by unfold firstEntry; split <;> omega

theorem first_le (a : Weight (T) k) (i : Fin n) :
    firstEntry i * (a.val i : ℤ) ≤ first n a.degree :=
  single_le_sum (f := fun j => firstEntry j * (a.val j : ℤ))
    (fun j _ => mul_nonneg (by have := first_pos j; omega) (Int.natCast_nonneg _)) (mem_univ i)

theorem first_pair_le (a : Weight (T) k) (i j : Fin n) (h : i ≠ j) :
    firstEntry i * (a.val i : ℤ) + firstEntry j * (a.val j : ℤ) ≤ first n a.degree := by
  have e := sum_le_sum_of_subset_of_nonneg (f := fun u => firstEntry u * (a.val u : ℤ))
    (subset_univ ({i,j} : Finset (Fin n)))
    (fun u _ _ => mul_nonneg (by have := first_pos u; omega) (Int.natCast_nonneg _))
  rw [sum_pair h] at e
  exact e

theorem eq_column (a : Weight (T) k) (h₁ : first n a.degree ≤ 2)
    (h₂ : (first n a.degree : ZMod 2) = 0) :
    ∃ r : ℕ, r ≤ n ∧ ∃ s, a = (K) r s := by
  by_cases h : ∃ i : Fin n, i.val+2 < n ∧ a.val i ≠ 0
  · obtain ⟨i,hi,hne⟩ := h
    have he : firstEntry i = 2 := ite_eq_left hi
    have hl := first_le hn a i
    rw [he] at hl
    have hi' : a.val i = 1 := by omega
    refine ⟨i.val+1,i.isLt,true,?_⟩
    rw [column_true]
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      simp [exterior, exteriorLabel,rank,hi',show i.val+1 ≠ n by omega]
    · have hj' := first_pair_le hn a i j (Ne.symm hj)
      rw [he,hi'] at hj'
      have hl := mul_le_mul_of_nonneg_right (first_pos j) (Int.natCast_nonneg (a.val j))
      have hz : a.val j = 0 := by omega
      simp only [exterior,exteriorLabel,rank,hz,Fin.ext_iff] at *
      split_ifs <;> omega
  push Not at h
  have hu : (U).val = n-1 := rfl
  have hv : (V).val = n-2 := rfl
  have he : a.val = Pi.single (U) (a.val (U)) + Pi.single (V) (a.val (V)) := by
    ext i
    by_cases e : i = (U)
    · subst i
      simp [Fin.ext_iff,hu,hv,show n-1 ≠ n-2 by omega]
    by_cases f : i = (V)
    · subst i
      simp [e]
    have ei : i.val ≠ n-1 := fun q => e (Fin.ext (q.trans hu.symm))
    have fi : i.val ≠ n-2 := fun q => f (Fin.ext (q.trans hv.symm))
    have ii : i.val < n := i.isLt
    have hi : i.val+2 < n := by omega
    simp [e,f,h i hi]
  have hf : first n a.degree = (a.val (U) : ℤ) + a.val (V) := by
    have hu' : firstEntry (U) = 1 := ite_eq_right (by omega)
    have hv' : firstEntry (V) = 1 := ite_eq_right (by omega)
    change (∑ i : Fin n, firstEntry i * (a.val i : ℤ)) = _
    conv_lhs => rw [he]
    simp [Pi.single_apply,mul_add,sum_add_distrib,hu',hv']
  have hn' : first n a.degree ≠ 1 := by intro e; rw [e] at h₂; norm_num at h₂
  have cases : (a.val (U) = 0 ∧ a.val (V) = 0) ∨ (a.val (U) = 2 ∧ a.val (V) = 0) ∨
      (a.val (U) = 0 ∧ a.val (V) = 2) ∨ (a.val (U) = 1 ∧ a.val (V) = 1) := by omega
  rcases cases with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · refine ⟨0,by omega,true,?_⟩
    rw [column_true]
    apply Subtype.ext
    rw [he,i,j]
    ext l
    simp [exterior,exteriorLabel,rank,show 0 ≠ n by omega,show 1 ≠ n by omega]
  · exact ⟨n,le_rfl,true,Subtype.ext (by rw [he,i,j,column_top];simp)⟩
  · exact ⟨n,le_rfl,false,Subtype.ext (by rw [he,i,j,column_top];simp)⟩
  · refine ⟨n-1,by omega,true,?_⟩
    rw [column_true]
    apply Subtype.ext
    rw [he,i,j]
    ext l
    simp only [exterior,exteriorLabel,rank,Pi.add_apply,Pi.single_apply,Fin.ext_iff,hu,hv]
    split_ifs <;> omega

theorem region_column (r : ℕ) (a : Weight (T) k) (ha : Region r a.degree) :
    ∃ u : ℕ, u ≤ n ∧ u ≤ r ∧ ∃ s, a = (K) u s := by
  obtain ⟨u,hu,s,rfl⟩ := eq_column hn hk a ha.1 ha.2.1
  have h := ha.2.2 s
  rw [boxes_column hn hk s u hu,ite_eq_right (by simp)] at h
  exact ⟨u,hu,by omega,s,rfl⟩

end CatLib.WZW.TypeD
