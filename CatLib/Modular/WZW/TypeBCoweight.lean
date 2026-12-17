/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:45:23 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBLetter
public import CatLib.Modular.WZW.CharacterDominance

/-! # Two dominance tests for column weights in type B

Doubling the first orthogonal coordinate and the total coordinate sum
makes both functionals integral on the spin coset as well. Parity of
the first one detects the root lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => B n hn
local notation "E" => exterior hn hk

theorem exterior_succ_degree (i : Fin n) :
    ((E) (i.val+1)).degree = ((E) i.val).degree + eps i := by
  ext j
  simp only [Weight.degree,exterior,exteriorLabel,rank,eps,Pi.add_apply,Fin.ext_iff]
  split_ifs <;> omega

def row (w : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun b := ∑ i, w i * b i
  map_zero' := by simp
  map_add' a b := by simp [mul_add,sum_add_distrib]

def firstEntry (i : Fin n) : ℤ := if i.val+1 = n then 1 else 2

def first (n : ℕ) : (Fin n → ℤ) →+ ℤ := row firstEntry

def boxes (n : ℕ) : (Fin n → ℤ) →+ ℤ := row (fun i => firstEntry i * (i.val+1 : ℤ))

theorem row_exterior_succ (w : Fin n → ℤ) (i : Fin n) :
    row w ((E) (i.val+1)).degree = w i * (if i.val+1 = n then 2 else 1) := by
  have e : ((E) (i.val+1)).degree =
      Pi.single i (if i.val+1 = n then (2 : ℤ) else 1) := by
    ext j
    simp only [Weight.degree,exterior,exteriorLabel,rank,Pi.single_apply,Fin.ext_iff]
    split_ifs <;> omega
  rw [e]
  simp [row,Pi.single_apply]

theorem first_exterior (r : ℕ) (hr : r ≤ n) :
    first n ((E) r).degree = if r = 0 then 0 else 2 := by
  cases r with
  | zero => simp [first,row,Weight.degree,exterior,exteriorLabel]
  | succ r =>
    rw [first,row_exterior_succ hn hk _ ⟨r,hr⟩]
    simp [firstEntry]
    split <;> norm_num

theorem boxes_exterior (r : ℕ) (hr : r ≤ n) :
    boxes n ((E) r).degree = 2 * (r : ℤ) := by
  cases r with
  | zero => simp [boxes,row,Weight.degree,exterior,exteriorLabel]
  | succ r =>
    rw [boxes,row_exterior_succ hn hk _ ⟨r,hr⟩]
    simp [firstEntry]
    split <;> ring

include hn in
theorem first_eps (i : Fin n) : first n (eps i) = if i.val = 0 then 2 else 0 := by
  have h := congrArg (first n) (exterior_succ_degree hn (k := 2) le_rfl i)
  rw [map_add,first_exterior hn le_rfl _ i.isLt,first_exterior hn le_rfl _ i.isLt.le] at h
  split_ifs at * <;> omega

include hn in
theorem boxes_eps (i : Fin n) : boxes n (eps i) = 2 := by
  have h := congrArg (boxes n) (exterior_succ_degree hn (k := 2) le_rfl i)
  rw [map_add,boxes_exterior hn le_rfl _ i.isLt,boxes_exterior hn le_rfl _ i.isLt.le] at h
  omega

theorem first_cartan (i : Fin n) : first n ((T).cartan i) = if i.val = 0 then 2 else 0 := by
  by_cases he : i.val+1 = n
  · rw [← eps_last hn i he,first_eps hn]
  let j : Fin n := ⟨i.val+1,by omega⟩
  have e := congrArg (first n) (eps_step hn i j rfl)
  rw [map_add,first_eps hn,first_eps hn] at e
  simpa [j] using e

theorem boxes_cartan (i : Fin n) : boxes n ((T).cartan i) = if i.val+1 = n then 2 else 0 := by
  by_cases he : i.val+1 = n
  · rw [← eps_last hn i he,boxes_eps hn,ite_eq_left he]
  let j : Fin n := ⟨i.val+1,by omega⟩
  have e := congrArg (boxes n) (eps_step hn i j rfl)
  rw [map_add,boxes_eps hn,boxes_eps hn] at e
  rw [ite_eq_right he]
  omega

def residue (n : ℕ) : (Fin n → ℤ) →+ ZMod 2 where
  toFun d := (first n d : ZMod 2)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem first_grading (i : Fin n) : residue n ((T).cartan i) = 0 := by
  change (first n ((T).cartan i) : ZMod 2) = 0
  rw [first_cartan hn]
  split <;> decide

theorem first_dominant (i : Fin n) : 0 ≤ first n ((T).cartan i) := by
  rw [first_cartan hn]
  split <;> omega

theorem boxes_dominant (i : Fin n) : 0 ≤ boxes n ((T).cartan i) := by
  rw [boxes_cartan hn]
  split <;> omega

end CatLib.WZW.TypeB
