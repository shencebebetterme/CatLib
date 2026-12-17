/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:34:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicExampleGeneration

/-! # Stabilization of all powers after one cycle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Fin.NatCast
variable {n : ℕ} [NeZero n] {r : ℕ} (e : Fin r ≃ Label n)

private theorem column (v : (laws e).regularAlgebra) (i : Fin r) :
    (laws e).basis.repr v i = v.val i (e.symm (unit n)) := by
  have h := congrArg (laws e).regularAlgebra.val ((laws e).basis.sum_repr v)
  simp only [map_sum,map_zsmul,show ∀ k, (laws e).regularAlgebra.val ((laws e).basis k) =
    (table e).regular k from (laws e).basis_val] at h
  have hi := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M i (e.symm (unit n))) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,FusionTable.regular,(laws e).rightUnit] at hi
  simpa [mul_ite] using hi

private def M := (table e).regular (e.symm (X n))

private theorem step (i j : Fin r) : M e i j = (coeff (X n) (e j) (e i) : ℤ) := by
  simp [M,FusionTable.regular,table]

private theorem gram (k : ℕ) (z : Label n) :
    (laws e).basis.repr (basis e (X n)^k * basis e (dual (X n))^k) (e.symm z) =
    ∑ i, (M e ^ k) (e.symm z) i * (M e ^ k) (e.symm (unit n)) i := by
  have hd : (table e).regular (e.symm (dual (X n))) = (M e).transpose := by
    simp only [M,← (laws e).regular_dual,Equiv.apply_symm_apply]
  rw [column]
  change (laws e).regularAlgebra.val (_ * _) _ _ = _
  simp only [map_mul,map_pow,basis,show ∀ k, (laws e).regularAlgebra.val ((laws e).basis k) =
    (table e).regular k from (laws e).basis_val,hd,← Matrix.transpose_pow,Matrix.mul_apply,
    Matrix.transpose_apply]
  rfl

private theorem nonneg (k : ℕ) (i j : Fin r) : 0 ≤ (M e ^ k) i j := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]; split <;> decide
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (ih _ _) (by rw [step]; positivity)

private theorem grade (k : ℕ) (i j : Fin r) (h : (M e ^ k) i j ≠ 0) :
    (e i).1 = k + (e j).1 := by
  induction k generalizing i j with
  | zero =>
    simp [Matrix.one_apply] at h
    simp [h]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    rw [step,Ne,Int.natCast_eq_zero] at h₂
    rw [ih i a h₁,coeff_grade h₂,Nat.cast_succ,add_assoc]
    rfl

private theorem row_step (i : Fin r) : ∃ j, M e i j ≠ 0 := by
  have h := dim_mul (dual (X n)) (e i)
  rw [← Equiv.sum_comp e] at h
  have hh : dim (dual (X n)) * dim (e i) ≠ 0 :=
    (Nat.mul_pos (degree_pos _) (degree_pos _)).ne'
  rw [h] at hh
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  refine ⟨j,?_⟩
  change ((table e) (e.symm (X n)) j i : ℤ) ≠ 0
  rw [(laws e).reciprocity]
  simpa [table] using (mul_ne_zero_iff.mp hj).1

private theorem advance (k : ℕ) (i a j : Fin r)
    (h : (M e ^ k) i a ≠ 0) (hj : M e a j ≠ 0) : (M e ^ (k+1)) i j ≠ 0 := by
  rw [pow_succ,Matrix.mul_apply]
  have m (b : Fin r) : 0 ≤ M e b j := by rw [step]; positivity
  exact (Finset.sum_pos' (fun b _ => mul_nonneg (nonneg e k i b) (m b))
    ⟨a,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (nonneg e k i a) h.symm)
    (lt_of_le_of_ne (m a) hj.symm)⟩).ne'

private theorem support (k : ℕ) (z : Label n) :
    (laws e).basis.repr (basis e (X n)^k * basis e (dual (X n))^k) (e.symm z) ≠ 0 ↔
    ∃ i, (M e ^ k) (e.symm z) i ≠ 0 ∧ (M e ^ k) (e.symm (unit n)) i ≠ 0 := by
  rw [gram]
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨i,mul_ne_zero_iff.mp hi⟩
  · rintro ⟨i,hz,hu⟩
    exact (Finset.sum_pos' (fun b _ => mul_nonneg (nonneg e k _ b) (nonneg e k _ b))
      ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (nonneg e k _ _) hz.symm)
      (lt_of_le_of_ne (nonneg e k _ _) hu.symm)⟩).ne'

theorem W_support_step (k : ℕ) (z : Label n) (h : W n k z ≠ 0) : W n (k+1) z ≠ 0 := by
  let f := (Fintype.equivFin (Label n)).symm
  obtain ⟨i,hi,hu⟩ := (support f k z).mp h
  obtain ⟨j,hj⟩ := row_step f i
  exact (support f (k+1) z).mpr ⟨j,advance f k _ _ _ hi hj,advance f k _ _ _ hu hj⟩

theorem W_stable (k : ℕ) (hk : n ≤ k) (z : Label n) : W n k z ≠ 0 ↔ z.1 = 0 := by
  constructor
  · let f := (Fintype.equivFin (Label n)).symm
    intro h
    obtain ⟨i,hi,hu⟩ := (support f k z).mp h
    simpa [unit] using (grade f k _ i hi).trans (grade f k _ i hu).symm
  · intro hz
    induction k, hk using Nat.le_induction with
    | base => simp [W_eq n le_rfl,hz]
    | succ k _ ih => exact W_support_step k z ih

theorem D_stable (k : ℕ) (hk : n ≤ k) : D n k = adjoint (X n) := by
  have h : {z : Label n | W n k z ≠ 0} = sector Finset.univ := by
    ext z
    rw [mem_neutral]
    exact W_stable k hk z
  rw [D,h,generated_eq (sector_closed _),adjoint_X]


end CatLib.Frobenius.CyclicExample
