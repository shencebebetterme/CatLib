/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:47:46 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Sizes
public import Mathlib.Data.Nat.Sqrt

/-! # Sorted dimension lists at the bounded codegrees -/

@[expose] public section
namespace CatLib.IsNearIntegralAt.Eight
set_option maxHeartbeats 1500000

def weight {α : Type*} (f : α → ℤ) (L : List α) := (L.map f).sum

@[simp] theorem weight_nil {α : Type*} (f : α → ℤ) : weight f [] = 0 := rfl
@[simp] theorem weight_cons {α : Type*} (f : α → ℤ) (a : α) (L : List α) :
    weight f (a :: L) = f a + weight f L := by simp [weight]

theorem weight_nonneg {α : Type*} (f : α → ℤ) (L : List α) (h : ∀ i ∈ L, 0 ≤ f i) :
    0 ≤ weight f L := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    rw [weight_cons]
    exact add_nonneg (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

def dims : ℕ → ℤ → ℤ → List (List ℤ)
  | 0, _, a => if a = 0 then [[]] else []
  | m+1, lo, a =>
    (List.range (a.toNat.sqrt + 1)).flatMap fun (i : ℕ) =>
      let d := (i : ℤ)
      if lo ≤ d ∧ ((m:ℤ)+1) * (d*d) ≤ a then
        (dims m d (a-d*d)).map (d :: ·)
      else []

theorem dim_bound (L : List ℤ) (lo : ℤ) (pos : 0 ≤ lo) (h : ∀ d ∈ L, lo ≤ d) :
    (L.length:ℤ) * (lo*lo) ≤ weight (fun i => i*i) L := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd := h d (by simp)
    have t := ih fun i hi => h i (by simp [hi])
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,weight_cons]
    nlinarith [mul_self_le_mul_self pos hd]

theorem dims_complete (L : List ℤ) (lo : ℤ) (pos : 0 ≤ lo) (h : ∀ d ∈ L, lo ≤ d)
    (sort : L.Pairwise (· ≤ ·)) :
    L ∈ dims L.length lo (weight (fun i => i*i) L) := by
  induction L generalizing lo with
  | nil => simp [dims]
  | cons d L ih =>
    have hd := h d (by simp)
    obtain ⟨a,s⟩ := List.pairwise_cons.mp sort
    have b := dim_bound L d (by omega) a
    have nn := weight_nonneg (fun i : ℤ => i*i) L (fun i _ => mul_self_nonneg i)
    rw [List.length_cons,dims,weight_cons]
    refine List.mem_flatMap.mpr ⟨d.toNat,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_)),?_⟩
    · rw [← Int.toNat_mul (by omega) (by omega)]
      omega
    · simp only [Int.toNat_of_nonneg (show 0 ≤ d by omega),add_sub_cancel_left]
      rw [ite_eq_left (And.intro hd (by linarith : ((L.length:ℤ)+1) * (d*d) ≤
        d*d + weight (fun i => i*i) L))]
      exact List.mem_map.mpr ⟨L,ih _ (by omega) a s,rfl⟩

def possibilities : List (Sizes × List ℤ) :=
  Sizes.candidates.flatMap fun a => (dims 6 1 (a.total-1)).map (a,·)

def equalCases : List (List ℤ) :=
  possibilities.filterMap fun (a,L) => if a.b = a.c then some L else none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem equal_cases : equalCases = [[1,1,1,2,2,3],[1,1,1,2,2,3]] := by decide +kernel

end CatLib.IsNearIntegralAt.Eight
