/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:30:07 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDLetter
public import CatLib.Modular.WZW.CharacterDominance

/-! # Dominance tests for column weights in type D

The first orthogonal coordinate and the two signed sums of orthogonal
coordinates are dominant functionals. Doubling makes them integral on
both spin cosets. Their values also detect parity constraints.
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
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false

theorem column_succ_degree (i : Fin n) :
    ((E) (i.val+1)).degree = ((E) i.val).degree + eps i := by
  ext j
  simp only [Weight.degree, exterior, exteriorLabel,rank, eps, Pi.add_apply, Fin.ext_iff]
  split_ifs <;> omega

def row (w : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun b := ∑ i, w i * b i
  map_zero' := by simp
  map_add' a b := by simp [mul_add, sum_add_distrib]

def firstEntry (i : Fin n) : ℤ := if i.val+2 < n then 2 else 1

/-- Twice the first orthogonal coordinate. -/
def first (n : ℕ) : (Fin n → ℤ) →+ ℤ := row firstEntry

def boxEntry (s : Bool) (i : Fin n) : ℤ :=
  if i.val+2 < n then 2*(i.val+1 : ℤ)
  else if (i.val+1 = n ↔ s = true) then n else (n : ℤ) - 2

/-- Twice the signed sum with sign `s` on the last coordinate. -/
def boxes (n : ℕ) (s : Bool) : (Fin n → ℤ) →+ ℤ := row (boxEntry s)

theorem row_exterior (w : Fin n → ℤ) (r : ℕ) (hr : r ≤ n) :
    row w ((E) r).degree = if r = 0 then 0 else if r = n then 2*w (U)
      else if r+1 = n then w (U) + w (V) else w ⟨r-1,by omega⟩ := by
  by_cases hz : r = 0
  · subst r
    simp [row,Weight.degree,exterior,exteriorLabel,rank,show 0 ≠ n by omega,show 1 ≠ n by omega]
  rw [ite_eq_right hz]
  by_cases he : r = n
  · have e : ((E) r).degree = Pi.single (U) 2 := by
      ext i
      simp only [Weight.degree,exterior,exteriorLabel,rank,Pi.single_apply,spinNode,Fin.ext_iff,ite_true]
      split_ifs <;> omega
    rw [ite_eq_left he,e]
    simp [row,Pi.single_apply,mul_comm]
  rw [ite_eq_right he]
  by_cases hp : r+1 = n
  · have e : ((E) r).degree = Pi.single (U) 1 + Pi.single (V) 1 := by
      ext i
      simp only [Weight.degree,exterior,exteriorLabel,rank,Pi.single_apply,Pi.add_apply,spinNode,Fin.ext_iff,
        Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> omega
    rw [ite_eq_left hp,e,map_add]
    simp [row,Pi.single_apply]
  let j : Fin n := ⟨r-1,by omega⟩
  have e : ((E) r).degree = Pi.single j 1 := by
    ext i
    simp only [Weight.degree,exterior,exteriorLabel,rank,Pi.single_apply,Fin.ext_iff,j]
    split_ifs <;> omega
  rw [ite_eq_right hp,e]
  simp [row,Pi.single_apply,j]

theorem first_exterior (r : ℕ) (hr : r ≤ n) :
    first n ((E) r).degree = if r = 0 then 0 else 2 := by
  rw [first,row_exterior hn hk _ r hr]
  simp only [firstEntry,spinNode]
  split_ifs <;> omega

theorem boxes_exterior (s : Bool) (r : ℕ) (hr : r ≤ n) :
    boxes n s ((E) r).degree = if r = n ∧ s = false then 2*(r : ℤ)-4 else 2*(r : ℤ) := by
  rw [boxes,row_exterior hn hk _ r hr]
  cases s <;> simp [boxEntry,spinNode] <;> split_ifs <;> omega

include hn in
theorem first_eps (i : Fin n) : first n (eps i) = if i.val = 0 then 2 else 0 := by
  have h := congrArg (first n) (column_succ_degree hn (k := 2) le_rfl i)
  rw [map_add,first_exterior hn le_rfl _ i.isLt,first_exterior hn le_rfl _ i.isLt.le] at h
  split_ifs at * <;> omega

include hn in
theorem boxes_eps (s : Bool) (i : Fin n) :
    boxes n s (eps i) = if i.val+1 = n ∧ s = false then -2 else 2 := by
  have h := congrArg (boxes n s) (column_succ_degree hn (k := 2) le_rfl i)
  rw [map_add,boxes_exterior hn le_rfl _ _ i.isLt,boxes_exterior hn le_rfl _ _ i.isLt.le] at h
  split_ifs at * <;> omega

theorem first_cartan (i : Fin n) : first n ((T).cartan i) = if i.val = 0 then 2 else 0 := by
  by_cases he : i.val+1 = n
  · let j : Fin n := ⟨n-2,by omega⟩
    rw [← eps_last hn j i (by dsimp [j]; omega) he, map_add,first_eps hn,first_eps hn]
    simp [j,show n-2 ≠ 0 by omega,show i.val ≠ 0 by omega]
  let j : Fin n := ⟨i.val+1,by omega⟩
  have e := congrArg (first n) (eps_step hn i j rfl)
  rw [map_add,first_eps hn,first_eps hn] at e
  simpa [j] using e

theorem boxes_cartan (s : Bool) (i : Fin n) :
    boxes n s ((T).cartan i) = if i = spinNode hn s then 4 else 0 := by
  by_cases he : i.val+1 = n
  · let j : Fin n := ⟨n-2,by omega⟩
    rw [← eps_last hn j i (by dsimp [j]; omega) he, map_add,boxes_eps hn,boxes_eps hn]
    cases s <;> simp [j,spinNode,Fin.ext_iff] <;>
      (try split_ifs) <;> omega
  let j : Fin n := ⟨i.val+1,by omega⟩
  have e := congrArg (boxes n s) (eps_step hn i j rfl)
  rw [map_add,boxes_eps hn,boxes_eps hn] at e
  cases s <;> simp [j,spinNode,Fin.ext_iff] at * <;>
    split_ifs at * <;> omega

end CatLib.WZW.TypeD
