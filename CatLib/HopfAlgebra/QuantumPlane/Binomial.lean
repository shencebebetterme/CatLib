/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:04:56 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Monomials
import Mathlib.Tactic.LinearCombination

/-! # A quantum binomial formula at primitive roots of unity -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumPlane
variable {k : Type*} [Field k]
namespace Gaussian

def coeff (w : k) : ℕ → ℕ → k
  | _, 0 => 1
  | 0, _+1 => 0
  | t+1, i+1 => w^(i+1) * coeff w t (i+1) + coeff w t i

variable (w : k)
theorem above (t i : ℕ) (h : t < i) : coeff w t i = 0 := by
  induction t generalizing i with
  | zero => cases i <;> simp_all [coeff]
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i => rw [coeff,ih _ (by omega),ih i (by omega),mul_zero,add_zero]

theorem diag (t : ℕ) : coeff w t t = 1 := by
  induction t with
  | zero => rw [coeff]
  | succ t ih => rw [coeff,above w t _ (by omega),mul_zero,zero_add,ih]

theorem lower (t i : ℕ) :
    (1-w^(i+1))*coeff w (t+1) (i+1) = (1-w^(t+1))*coeff w t i := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => rw [diag,diag]
    | succ i => rw [above w 1 _ (by omega),above w 0 _ (by omega),mul_zero,mul_zero]
  | succ t ih =>
    have e : (w^i - w^(t+1))*coeff w (t+1) i =
        w^i * ((1-w^(t+1))*coeff w t i) := by
      cases i with
      | zero => simp [coeff]
      | succ i =>
        have h := ih i
        rw [coeff] at h ⊢
        linear_combination - h
    rw [coeff]
    linear_combination w^(i+1) * ih i - w * e

variable {w} {n : ℕ}
theorem vanish (hw : IsPrimitiveRoot w n) (i : ℕ) (hi : 0 < i) (lt : i < n) :
    coeff w n i = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have e := lower w t j
  rw [hw.pow_eq_one,sub_self,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left fun h =>
    Nat.not_dvd_of_pos_of_lt hi lt (hw.dvd_of_pow_eq_one _ (sub_eq_zero.mp h).symm)

end Gaussian

open Gaussian Finset
variable {B : Type*} [Ring B] [Algebra k B] {w : k} {a b : B}

theorem quantum_binomial (h : b * a = w • (a * b)) (t : ℕ) :
    (a+b)^t = ∑ i ∈ range (t+1), coeff w t i • (a^(t-i) * b^i) := by
  induction t with
  | zero => simp [coeff]
  | succ t ih =>
    rw [pow_succ,ih,mul_add,sum_mul,sum_mul]
    let U (i : ℕ) := (w^i * coeff w t i) • (a^(t+1-i) * b^i)
    let V (i : ℕ) := coeff w t i • (a^(t-i) * b^(i+1))
    have left : (∑ i ∈ range (t+1), (coeff w t i • (a^(t-i)*b^i)) * a) =
        ∑ i ∈ range (t+2), U i := by
      rw [sum_range_succ U,show U (t+1) = 0 by simp [U,above w t (t+1) (by omega)],add_zero]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      dsimp only [U]
      rw [smul_mul_assoc,mul_assoc,pow_mul h,mul_smul_comm,smul_smul,mul_comm (coeff w t i),
        ← mul_assoc,← pow_succ,show t-i+1 = t+1-i by omega]
    have right : (∑ i ∈ range (t+1), (coeff w t i • (a^(t-i)*b^i)) * b) =
        ∑ i ∈ range (t+1), V i := by
      apply sum_congr rfl
      intro i _
      simp only [V,pow_succ,smul_mul_assoc,mul_assoc]
    rw [left,right,sum_range_succ' U,add_right_comm,← sum_add_distrib,
      sum_range_succ' (fun i => coeff w (t+1) i • (a^(t+1-i)*b^i))]
    congr 1
    · apply sum_congr rfl
      intro i _
      dsimp only [U,V]
      rw [coeff,add_smul,Nat.add_sub_add_right]
    · simp [U,coeff]

/-- The mixed terms vanish at any primitive n-th root. -/
theorem add_pow_root {n : ℕ} [NeZero n] (hw : IsPrimitiveRoot w n)
    (h : b * a = w • (a * b)) : (a+b)^n = a^n + b^n := by
  rw [quantum_binomial h,sum_range_succ,sum_eq_single 0]
  · simp [coeff,Gaussian.diag]
  · intro i hi hne
    rw [vanish hw i (Nat.pos_of_ne_zero hne) (mem_range.mp hi),zero_smul]
  · simp [NeZero.pos n]

end CatLib.QuantumPlane
