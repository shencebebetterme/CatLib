/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 17:25:06 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # Rigidity of a split integral Gram factor

An integral left inverse fixes the number of nonzero columns in
every integral Gram factorization. Nonnegativity then recovers the
columns up to a permutation.
-/

@[expose] public section
namespace CatLib.IntegralGram
open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq κ]
    (F : Matrix ι ν ℤ) (H : Matrix ι κ ℤ) (R : Matrix κ ι ℤ)
    (gram : F * Fᵀ = H * Hᵀ) (left : R * H = 1) (dom : ∀ j, ∃ i, F i j ≠ 0)

include gram left in
private theorem orthogonal : (R * F) * (R * F)ᵀ = 1 := by
  calc
    _ = R * (F * Fᵀ) * Rᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = (R * H) * (R * H)ᵀ := by rw [gram]; simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [left, transpose_one, Matrix.one_mul]

include gram left dom

/-- If `F Fᵀ = H Hᵀ`, `H` has an integral left inverse and `F` has no zero columns,
the two integral matrices have the same number of columns. The point is that
the diagonal of an integral orthogonal projection consists of zeros and ones. -/
theorem card : Fintype.card ν = Fintype.card κ := by
  classical
  let E := R * F
  have orth : E * Eᵀ = 1 := orthogonal F H R gram left
  have factor : H * E = F := by
    let D := H * R - 1
    have zero : D * H = 0 := by simp [D, Matrix.sub_mul, Matrix.mul_assoc, left]
    have eq : D * F * (D * F)ᵀ = 0 := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D F, gram,
        ← Matrix.mul_assoc D H, zero, Matrix.zero_mul, Matrix.zero_mul]
    have z : D * F = 0 := by
      ext i j
      exact congr_fun (dotProduct_self_eq_zero.mp
        (show (D * F) i ⬝ᵥ (D * F) i = 0 from congrArg (fun M => M i i) eq)) j
    simpa [D, Matrix.sub_mul, Matrix.mul_assoc, E, sub_eq_zero] using z
  let P := Eᵀ * E
  have symm : Pᵀ = P := by simp [P]
  have idem : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Eᵀ E, orth, Matrix.mul_one]
  have fp : F * P = F := by
    rw [← factor, Matrix.mul_assoc]
    unfold P
    rw [← Matrix.mul_assoc E Eᵀ, orth, Matrix.one_mul]
  have diag (j : ν) : P j j = 1 := by
    have h : P j ⬝ᵥ P j = P j j := by
      change (P * Pᵀ) j j = _
      rw [symm, idem]
    have ne : P j j ≠ 0 := by
      intro hz
      have z := dotProduct_self_eq_zero.mp (h.trans hz)
      obtain ⟨i, hi⟩ := dom j
      apply hi
      calc
        F i j = (F * Pᵀ) i j := by rw [symm, fp]
        _ = 0 := by change F i ⬝ᵥ P j = 0; rw [z, dotProduct_zero]
    have le : P j j * P j j ≤ P j j :=
      (Finset.single_le_sum (f := fun k => P j k * P j k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq h
    have pos : 0 < P j j := lt_of_le_of_ne ((mul_self_nonneg _).trans le) ne.symm
    exact le_antisymm ((mul_le_mul_iff_right₀ pos).mp (by simpa using le)) (by omega)
  have trace_eq : P.trace = (Fintype.card κ : ℤ) := by
    rw [show P = Eᵀ * E from rfl, trace_mul_comm, orth, trace_one]
  simpa [Matrix.trace, diag] using trace_eq

/-- With a split integral Gram factor, every nonnegative realization without
zero columns is obtained by permuting those columns. -/
theorem equiv (posF : ∀ i j, 0 ≤ F i j) (posH : ∀ i j, 0 ≤ H i j) :
    ∃ e : κ ≃ ν, ∀ i j, F i (e j) = H i j := by
  classical
  let E := R * F
  have orth : E * Eᵀ = 1 := orthogonal F H R gram left
  have recov : F * Eᵀ = H := by
    rw [show E = R * F from rfl, transpose_mul, ← Matrix.mul_assoc, gram, Matrix.mul_assoc,
      ← transpose_mul, left, transpose_one, Matrix.mul_one]
  have row (a : κ) : ∃ j, E a j ≠ 0 ∧ ∀ l, l ≠ j → E a l = 0 := by
    have h : ∑ i, E a i * E a i = 1 := by
      change (E * Eᵀ) a a = 1
      rw [orth, Matrix.one_apply_eq]
    obtain ⟨j, hj, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have nz : E a j ≠ 0 := fun z => hn (by simp [z])
    refine ⟨j, nz, fun l hl => ?_⟩
    rw [← Finset.add_sum_erase _ _ hj] at h
    have b := Finset.single_le_sum (s := Finset.univ.erase j)
      (f := fun i => E a i * E a i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
    have p : 0 < E a j * E a j := mul_self_pos.mpr nz
    have z := mul_self_nonneg (E a l)
    apply eq_zero_of_mul_self_eq_zero
    omega
  choose f nz van using row
  have prod (a : κ) (b : ν → ℤ) :
      ∑ l, b l * E a l = b (f a) * E a (f a) := by
    apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
    intro i _ hi
    simp [van a i hi]
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have h : (E * Eᵀ) i j = 0 := by rw [orth, Matrix.one_apply_ne ne]
    change ∑ l, E i l * E j l = 0 at h
    rw [prod j (E i), ← eq] at h
    exact mul_ne_zero (nz i) (eq.symm ▸ nz j) h
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, (card F H R gram left dom).symm⟩
  refine ⟨Equiv.ofBijective f bij, fun i j => ?_⟩
  have h (a : ι) : H a j = F a (f j) * E j (f j) := by
    rw [← recov]
    exact prod j (F a)
  have t : E j (f j) * E j (f j) = 1 := by
    rw [← prod j (E j)]
    change (E * Eᵀ) j j = 1
    rw [orth, Matrix.one_apply_eq]
  have one : E j (f j) = 1 := by
    obtain ⟨a, ha⟩ := dom (f j)
    have h₁ := posH a j
    rw [h a] at h₁
    have p : 0 ≤ E j (f j) :=
      nonneg_of_mul_nonneg_right h₁ (lt_of_le_of_ne (posF _ _) (Ne.symm ha))
    nlinarith
  rw [h, one, mul_one]
  rfl

end CatLib.IntegralGram
