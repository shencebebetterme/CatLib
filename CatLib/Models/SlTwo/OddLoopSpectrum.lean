/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Algebra.ChebyshevSpectrum
public import CatLib.Models.SlTwo.Bracket
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Odd level loop spectrum from two Chebyshev relations
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Bracket
open Polynomial Finset

variable {A : ℂˣ} {m : ℕ}

/-- Powers of a primitive root agree exactly when the exponents agree modulo the order. -/
theorem pow_eq_pow_iff {n : ℕ} (hA : IsPrimitiveRoot A n) {a b : ℕ} :
    (A : ℂ) ^ a = (A : ℂ) ^ b ↔ a % n = b % n := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_inj_mod,
    ← hA.eq_orderOf]

variable (hA : IsPrimitiveRoot A (2 * (2 * m + 1)))
include hA

/-- Half the order gives `-1`. -/
theorem pow_half : (A : ℂ) ^ (2 * m + 1) = -1 := by
  exact ((IsPrimitiveRoot.coe_units_iff.mpr hA).pow (by omega) (Nat.mul_comm _ _)).eq_neg_one_of_two_right

/-- The values of the loops round fewer than `m` strands and their negatives are distinct. -/
private theorem injOn_signedLoopEigen : Set.InjOn
    (fun j => if j < m then loopEigen A j else -loopEigen A (j - m))
    (range (2 * m) : Finset ℕ) := by
  have key : ∀ a b : ℕ, 0 < a → a < 2 * (2 * m + 1) → b < 2 * (2 * m + 1) →
      -((A : ℂ) ^ a + ((A : ℂ) ^ a)⁻¹) = -((A : ℂ) ^ b + ((A : ℂ) ^ b)⁻¹) →
      a = b ∨ a + b = 2 * (2 * m + 1) := by
    intro a b h0 ha hb h
    rw [neg_inj] at h
    have ha0 : (A : ℂ) ^ a ≠ 0 := pow_ne_zero _ A.ne_zero
    have hb0 : (A : ℂ) ^ b ≠ 0 := pow_ne_zero _ A.ne_zero
    rcases mul_eq_zero.1 (show ((A : ℂ) ^ a - (A : ℂ) ^ b) * ((A : ℂ) ^ a * (A : ℂ) ^ b - 1) = 0 by
      field_simp at h
      linear_combination h) with h1 | h1
    · refine .inl ?_
      rw [sub_eq_zero, pow_eq_pow_iff hA, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      exact h1
    · refine .inr ?_
      rw [sub_eq_zero, ← pow_add, ← pow_zero (A : ℂ), pow_eq_pow_iff hA, Nat.zero_mod] at h1
      rcases lt_or_ge (a + b) (2 * (2 * m + 1)) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h1
        omega
  let e : ℕ → ℕ := fun j => if j < m then 2 * j + 2 else 2 * m + 1 + (2 * (j - m) + 2)
  have he : ∀ j, (if j < m then loopEigen A j else -loopEigen A (j - m)) =
      -((A : ℂ) ^ e j + ((A : ℂ) ^ e j)⁻¹) := fun j => by
    simp only [e]
    split_ifs
    · exact loopEigen_eq A j
    · rw [loopEigen_eq, pow_add _ (2 * m + 1), pow_half hA, neg_one_mul, inv_neg]
      ring
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  simp only [he] at h
  have := key _ _ (by simp only [e]; split_ifs <;> omega) (by simp only [e]; split_ifs <;> omega)
    (by simp only [e]; split_ifs <;> omega) h
  simp only [e] at this
  split_ifs at this <;> omega

/-- The loops round fewer than `m` strands have distinct values. -/
theorem injOn_loopEigen_of_odd : Set.InjOn (loopEigen A) (range m : Finset ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact injOn_signedLoopEigen hA (by simp; omega) (by simp; omega) (by simp [hi, hj, h])

/-- The loops round fewer than `m` strands have values with distinct squares. -/
theorem injOn_sq_loopEigen_of_odd :
    Set.InjOn (fun j => loopEigen A j ^ 2) (range m : Finset ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
  · exact injOn_loopEigen_of_odd hA (by simpa using hi) (by simpa using hj) e
  · have := injOn_signedLoopEigen hA (x₁ := i) (by simp; omega) (x₂ := j + m) (by simp; omega)
      (by simp [hi, e])
    omega

/-- The values of the loops and their negatives are roots of `S_(r-1)`. -/
private theorem chebyshevS_eval_signedLoopEigen {j : ℕ} (hj : j < 2 * m) :
    (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)).eval
      (if j < m then loopEigen A j else -loopEigen A (j - m)) = 0 := by
  suffices key : ∀ i < m, (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)).eval (loopEigen A i) = 0 by
    split_ifs with h
    · exact key j h
    · have h2 := congrArg (eval (loopEigen A (j - m))) (Chebyshev.S_comp_neg_X ℂ (2 * m))
      rw [eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_neg, eval_one,
        key _ (by omega), mul_zero] at h2
      exact h2
  intro i hi
  have h := Chebyshev.S_eval_neg_add_inv_mul (pow_ne_zero (2 * i + 2) A.ne_zero) (2 * m)
  rw [← loopEigen_eq] at h
  have h1 : ((A : ℂ) ^ (2 * i + 2)) ^ (2 * m + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, pow_half hA, Even.neg_one_pow ⟨i + 1, by ring⟩]
  rw [inv_pow, h1, inv_one, sub_self, mul_zero] at h
  refine (mul_eq_zero.1 h).resolve_right fun h2 => ?_
  rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ A.ne_zero), ← pow_add,
    ← pow_zero (A : ℂ), pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
  omega

/-- Both spectral equations hold on every loop eigenvalue. -/
theorem chebyshev_loopEigen {j : ℕ} (hj : j < m) :
    aeval (loopEigen A j) (Chebyshev.S ℂ ((2*m : ℕ) : ℤ)) = 0 ∧
      aeval (loopEigen A j) (Chebyshev.C ℂ ((2*m+1 : ℕ) : ℤ) + 2) = 0 := by
  constructor
  · simpa [hj,Chebyshev.aeval_S] using
      chebyshevS_eval_signedLoopEigen hA (j := j) (by omega)
  rw [map_add,map_ofNat,Chebyshev.aeval_C,loopEigen_eq,neg_add,
    ← inv_neg,Chebyshev.C_eval_add_inv (neg_ne_zero.mpr (pow_ne_zero _ A.ne_zero))]
  have he : (-((A : ℂ) ^ (2*j+2))) ^ (2*m+1) = -1 := by
    rw [(odd_two_mul_add_one m).neg_pow,← pow_mul,mul_comm,pow_mul,pow_half hA,
      Even.neg_one_pow ⟨j+1,by ring⟩]
  rw [he]
  norm_num

variable {B : Type*} [Ring B] [Algebra ℂ B] {x : B}

/-- A polynomial that vanishes at the values of the loops kills what `S_(r-1)` and `T_r + 2`
kill. -/
theorem aeval_eq_zero_of_eval_loopEigen_of_odd
    (hS : aeval x (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0)
    (hC : aeval x (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0) {Q : ℂ[X]}
    (hQ : ∀ j < m, Q.eval (loopEigen A j) = 0) : aeval x Q = 0 := by
  obtain ⟨hmon, hdeg⟩ := Chebyshev.monic_S_and_natDegree ℂ (2 * m)
  set Q' := Q * (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) - 2)
  have hdiv : Q' %ₘ Chebyshev.S ℂ ((2 * m : ℕ) : ℤ) = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := range (2 * m))
      (injOn_signedLoopEigen hA) ((degree_modByMonic_lt Q' hmon).trans_eq (by
        rw [card_range, degree_eq_natDegree hmon.ne_zero, hdeg])) fun j hj => ?_
    rw [modByMonic_eq_sub_mul_div Q', eval_sub, eval_mul (p := Chebyshev.S ℂ _),
      chebyshevS_eval_signedLoopEigen hA (mem_range.1 hj), zero_mul, sub_zero]
    simp only [Q', eval_mul, eval_sub, eval_ofNat]
    split_ifs with h
    · rw [hQ j h, zero_mul]
    · have h1 : ((A : ℂ) ^ (2 * (j - m) + 2)) ^ (2 * m + 1) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, pow_half hA, Even.neg_one_pow ⟨j - m + 1, by ring⟩]
      rw [loopEigen_eq, neg_neg, Chebyshev.C_eval_add_inv (pow_ne_zero _ A.ne_zero),
        h1]
      norm_num
  have h0 : aeval x Q' = 0 := by
    rw [← modByMonic_add_div Q' (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)), hdiv, zero_add, map_mul, hS,
      zero_mul]
  simp only [Q', map_mul, map_sub, map_add, map_ofNat] at h0 hC
  rw [eq_neg_of_add_eq_zero_left hC, show (-2 - 2 : B) = algebraMap ℂ B (-4) by
    rw [map_neg, map_ofNat]; norm_num, ← Algebra.commutes, ← Algebra.smul_def] at h0
  exact (smul_eq_zero_iff_right (by norm_num : (-4 : ℂ) ≠ 0)).1 h0

end CatLib.SlTwo.Bracket
