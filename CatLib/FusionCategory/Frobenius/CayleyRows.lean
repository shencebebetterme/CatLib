/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:17:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CayleyOmega

/-! # Infinitesimal row operations on a determinant power

The row operator differentiates in row `a` and inserts row `b`. Its
commutator with a partial derivative is supported only on row `b`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Cayley
open Finset MvPolynomial Equiv
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]

def row (a b : J) (f : Poly J K) : Poly J K :=
  ∑ j, X (b, j) * pderiv (a, j) f

theorem row_comm (a b i j : J) (f : Poly J K) :
    pderiv (i, j) (row a b f) = row a b (pderiv (i, j) f) +
      if i = b then pderiv (a, j) f else 0 := by
  unfold row
  simp only [map_sum, pderiv_mul, sum_add_distrib, pderiv_comm (i, j) (a, _)]
  rw [add_comm]
  congr 1
  rw [Fintype.sum_eq_single j]
  · by_cases h : i = b
    · subst i; simp
    · rw [pderiv_X_of_ne (fun e => h (congrArg Prod.fst e.symm)), zero_mul, ite_eq_right h]
  · intro l hl
    rw [pderiv_X_of_ne (fun e => hl (congrArg Prod.snd e)), zero_mul]

omit [Fintype J] in
private theorem skip (σ : J → J) (a j : J) {s : Finset J} (ha : a ∉ s) :
    pderiv (a, j) (∏ i ∈ s, (X (i, σ i) : Poly J K)) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact (by simp)
  | @insert i s hi ih =>
    rw [prod_insert hi, pderiv_mul, ih (fun h => ha (mem_insert_of_mem h)),
      pderiv_X_of_ne, zero_mul, mul_zero, add_zero]
    intro e
    exact ha (mem_insert.mpr (Or.inl (congrArg Prod.fst e.symm)))

private theorem row_term (a b : J) (σ : J → J) :
    row a b (∏ i, (X (i, σ i) : Poly J K)) =
      ∏ i, ((generic J K).updateRow a (generic J K b)) i (σ i) := by
  rw [← mul_prod_erase _ _ (mem_univ a),
      ← mul_prod_erase _ (fun i => ((generic J K).updateRow a (generic J K b)) i (σ i))
        (mem_univ a), Matrix.updateRow_self]
  unfold row
  simp only [pderiv_mul, skip σ a _ (notMem_erase _ _), mul_zero, add_zero]
  rw [Fintype.sum_eq_single (σ a)]
  · rw [pderiv_X_self, one_mul]
    refine congrArg (fun z => X (b, σ a) * z) (prod_congr rfl fun i hi => ?_)
    rw [Matrix.updateRow_ne (ne_of_mem_erase hi)]
    rfl
  · intro j hj
    rw [pderiv_X_of_ne (fun e => hj (congrArg Prod.snd e.symm)), zero_mul, mul_zero]

theorem row_D (a b : J) :
    row a b (D J K) = if a = b then D J K else 0 := by
  have e : row a b (D J K) = ((generic J K).updateRow a (generic J K b)).det := by
    rw [D, ← Matrix.det_transpose, Matrix.det_apply',
      ← Matrix.det_transpose ((generic J K).updateRow a (generic J K b)), Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    unfold row
    simp only [map_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← map_intCast (C : K →+* Poly J K)]
    simp only [pderiv_C_mul, mul_left_comm (X _) (C _), ← mul_sum]
    exact congrArg _ (row_term a b σ)
  rw [e]
  split
  · subst b; simp [D]
  · exact Matrix.det_updateRow_eq_zero (Ne.symm ‹a ≠ b›)

theorem row_power (a b : J) (n : ℕ) :
    row a b (D J K ^ (n + 1)) =
      if a = b then (n + 1 : K) • D J K ^ (n + 1) else 0 := by
  have e : row a b (D J K ^ (n + 1)) = ((n + 1 : ℕ) : Poly J K) * D J K ^ n * row a b (D J K) := by
    unfold row
    simp only [pderiv_pow, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ac_rfl
  rw [e, row_D]
  split
  · rw [smul_eq_C_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one, pow_succ,
      mul_assoc]
  · rw [mul_zero]

theorem value_row (a b : J) (f : Poly J K) :
    value 1 (row a b f) = value 1 (pderiv (a, b) f) := by
  simp [value, row, map_sum, Matrix.one_apply]

end CatLib.Frobenius.Cayley
