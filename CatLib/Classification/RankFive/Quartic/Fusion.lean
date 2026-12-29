/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:46:40 +08:00
-/
module

public import CatLib.Classification.RankFive.OrdinaryMatrix
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds from the positive row

In a self-dual fusion ring with no nontrivial invertible objects, the
smallest nontrivial dimension satisfies `d² ≥ 1 + d`. A sign character
forces at least two nontrivial summands, giving `d² ≥ 1 + 2d`.
-/

@[expose] public section
namespace CatLib.RankFive.OrdinaryMatrix
variable {m : DescentMatrix} (M : OrdinaryMatrix m)
open Finset

lemma weight_ne (i : Fin 5) : (m.x i : ℂ) ≠ 0 := by
  exact_mod_cast (m.xpos i).ne'

/-- Weighted column orthogonality, dual to the given row relations. -/
lemma column (i j : Fin 5) :
    ∑ t, (m.x t : ℂ) * M.A t i * M.A t j = if i = j then 1 else 0 := by
  let B := M.A.transpose * Matrix.diagonal (fun t => (m.x t : ℂ))
  have prod : M.A * B = 1 := by
    apply Matrix.ext
    intro a b
    dsimp only [B]
    rw [← Matrix.mul_assoc,Matrix.mul_diagonal,Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    split
    · subst b
      simp_rw [← pow_two, M.square]
      exact inv_mul_cancel₀ (weight_ne _)
    · rw [M.orthogonal a b (by assumption),zero_mul]
  have eq := Matrix.ext_iff.mpr (mul_eq_one_comm.mp prod) i j
  dsimp only [B] at eq
  rw [Matrix.mul_apply,Matrix.one_apply] at eq
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at eq
  simpa only [mul_comm, mul_left_comm, mul_assoc] using eq

private noncomputable def mult (a b c : Fin 5) : ℕ := (M.fusion a b c).choose

private lemma mult_eq (a b c : Fin 5) :
    (M.mult a b c : ℂ) = ∑ i, (m.x i : ℂ) * M.A i a * M.A i b * M.A i c :=
  (M.fusion a b c).choose_spec.symm

private lemma unit_mult (a : Fin 5) : M.mult a a 0 = 1 := by
  suffices (M.mult a a 0 : ℂ) = 1 by exact_mod_cast this
  simp only [M.mult_eq, M.unit, mul_one, M.column, ite_true]

private lemma row_square (t a : Fin 5) :
    (M.A t a).re ^ 2 = 1 +
      ∑ j ∈ univ.erase 0, (M.mult a a j : ℝ) * (M.A t j).re := by
  have eq : ∑ j, (M.mult a a j : ℂ) * M.A t j = M.A t a ^ 2 := by
    simp_rw [M.mult_eq, sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum]
    rw [sum_eq_single t]
    · simp_rw [← pow_two, M.square]
      have ne := weight_ne (m := m) t
      field_simp
    · intro i _ h
      rw [M.orthogonal i t h]
      simp
    · simp
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin 5)), M.unit_mult, M.unit] at eq
  apply Complex.ofReal_injective
  push_cast
  simpa only [M.real, Nat.cast_one, mul_one] using eq.symm

/-- Ordinary (positive) dimensions. -/
noncomputable def dim (a : Fin 5) : ℝ := (M.A 0 a).re

lemma dim_weight (a : Fin 5) : M.dim a ^ 2 * m.x 0 = m.x a := by
  apply Complex.ofReal_injective
  dsimp only [dim]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, M.real, M.weight, div_mul_cancel₀ _ (weight_ne _)]

lemma dim_gt_one (a : Fin 5) (ha : a ≠ 0) : 1 < M.dim a := by
  have h : 1 < M.dim a ^ 2 := (mul_lt_mul_iff_left₀ (m.xpos 0)).mp
    (by rw [one_mul, M.dim_weight]; exact m.xmin a ha)
  nlinarith only [h, show 0 < M.dim a from M.pos a]

private lemma occurs (a : Fin 5) (ha : a ≠ 0) :
    ∃ j ∈ univ.erase 0, 0 < M.mult a a j := by
  by_contra! h
  have q := M.row_square 0 a
  have zero : ∑ j ∈ univ.erase 0, (M.mult a a j : ℝ) * (M.A 0 j).re = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [Nat.eq_zero_of_le_zero (h j hj),Nat.cast_zero,zero_mul]
  rw [zero] at q
  have gt := M.dim_gt_one a ha
  dsimp [dim] at gt
  nlinarith

private lemma min_estimate (a : Fin 5) (ha : a ≠ 0) :
    ∃ i, i ≠ 0 ∧ M.dim i ≤ M.dim a ∧
      1 + (∑ j ∈ univ.erase 0, (M.mult i i j : ℝ)) * M.dim i ≤ M.dim i ^ 2 := by
  obtain ⟨i,hi,hmin⟩ := (univ.erase (0 : Fin 5)).exists_min_image M.dim
    ⟨a, mem_erase.mpr ⟨ha,mem_univ a⟩⟩
  refine ⟨i,(mem_erase.mp hi).1,hmin a (mem_erase.mpr ⟨ha,mem_univ a⟩),?_⟩
  rw [sum_mul,show M.dim i ^ 2 = _ from M.row_square 0 i]
  exact add_le_add le_rfl (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hmin j hj) (Nat.cast_nonneg _))

lemma dim_lower (a : Fin 5) (ha : a ≠ 0) : 8/5 ≤ M.dim a := by
  obtain ⟨i,hi,hmin,eq⟩ := M.min_estimate a ha
  obtain ⟨j,hj,nonzero⟩ := M.occurs i hi
  have h : (1:ℝ) ≤ ∑ k ∈ univ.erase 0, (M.mult i i k : ℝ) := by
    exact le_trans (show (1 : ℝ) ≤ (M.mult i i j : ℝ) by exact_mod_cast nonzero)
      (single_le_sum (f := fun k => (M.mult i i k : ℝ)) (fun k _ => Nat.cast_nonneg _) hj)
  have e := mul_le_mul_of_nonneg_right h (show 0 ≤ M.dim i from (M.pos i).le)
  apply le_trans _ hmin
  by_contra! lt
  nlinarith only [e,eq,lt,M.dim_gt_one i hi, mul_nonneg
    (sub_nonneg.mpr lt.le) (show 0 ≤ 8/5 + M.dim i - 1 by linarith [M.dim_gt_one i hi])]

private lemma sign_count (t : Fin 5) (sign : ∀ j, M.A t j ^ 2 = 1)
    (i : Fin 5) (hi : i ≠ 0) :
    (2:ℝ) ≤ ∑ k ∈ univ.erase 0, (M.mult i i k : ℝ) := by
  let e := fun k => (M.A t k).re
  have sq (k : Fin 5) : e k ^ 2 = 1 := by
    apply Complex.ofReal_injective
    dsimp only [e]
    rw [Complex.ofReal_pow, M.real, sign, Complex.ofReal_one]
  obtain ⟨j,hj,nonzero⟩ := M.occurs i hi
  have hsum : ∑ k ∈ univ.erase 0, (M.mult i i k : ℝ) * e k = 0 := by
    have q := M.row_square t i
    change e i ^ 2 = 1 + ∑ k ∈ univ.erase 0, (M.mult i i k : ℝ) * e k at q
    rw [sq] at q
    exact (add_left_cancel (q.symm.trans (add_zero 1).symm))
  let f := fun k => (M.mult i i k : ℝ) + (M.mult i i k : ℝ) * e k * e j
  have nn (k : Fin 5) (_ : k ∈ univ.erase 0) : 0 ≤ f k := by
    have h : 0 ≤ 1 + e k * e j := by
      rcases sq_eq_one_iff.mp (sq k) with h|h <;>
        rcases sq_eq_one_iff.mp (sq j) with g|g <;> rw [h,g] <;> norm_num
    simpa only [f,mul_add,mul_one,mul_assoc] using mul_nonneg
      (Nat.cast_nonneg (α := ℝ) (M.mult i i k)) h
  have one : (1:ℝ) ≤ M.mult i i j := by exact_mod_cast nonzero
  have lb : 2 ≤ f j := by
    dsimp only [f]
    rw [mul_assoc, ← pow_two, sq, mul_one]
    linarith
  have ub := single_le_sum (f := f) nn hj
  dsimp only [f] at ub
  rw [sum_add_distrib, ← sum_mul, hsum, zero_mul, add_zero] at ub
  exact lb.trans ub

/-- A sign character strengthens the bound on every nontrivial dimension. -/
lemma dim_lower_of_sign (t : Fin 5) (sign : ∀ j, M.A t j ^ 2 = 1)
    (a : Fin 5) (ha : a ≠ 0) : 2 ≤ M.dim a := by
  obtain ⟨i,hi,hmin,eq⟩ := M.min_estimate a ha
  have e := mul_le_mul_of_nonneg_right (M.sign_count t sign i hi)
    (show 0 ≤ M.dim i from (M.pos i).le)
  apply le_trans _ hmin
  by_contra! lt
  linarith only [e,eq,mul_nonneg (sub_nonneg.mpr lt.le)
    (show 0 ≤ M.dim i from (M.pos i).le)]

end CatLib.RankFive.OrdinaryMatrix
