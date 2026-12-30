/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.DiagonalNichols.Adjoint
public import Mathlib.Tactic.Linarith
public import CatLib.HopfAlgebra.SkewFamily.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section
/-!
# Strings of skew primitive elements in a bialgebra

The braided adjoints of one member of a skew primitive family on another have coproduct
`z n ⊗ 1 + ∑ r, c r • x i ^ r * g i ^ (n - r) * g j ⊗ z (n - r)`, where `c r` is a Gaussian
binomial times `∏ (1 - q ^ s * Q)` over `n - r ≤ s < n`, for `q = q i i` and `Q = q i j * q j i`.
So the element of length `n + 1` is skew primitive when `q ^ n * Q = 1`.

## Main statements

* `CatLib.HopfCohomology.Pointed.SkewFamily.comul_string`: the coproduct.
* `CatLib.HopfCohomology.Pointed.SkewFamily.comul_string_of_edge`: the skew primitive one.
-/

noncomputable section
set_option maxHeartbeats 800000

open TensorProduct Coalgebra

namespace CatLib.HopfCohomology.Pointed

variable {k A Γ ι : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]
  (F : SkewFamily k A Γ ι)

/-- The image of the `n`-th braided adjoint of the `i`-th member on the `j`-th. -/
def SkewFamily.string (i j : ι) (n : ℕ) : A :=
  FreeAlgebra.lift k F.x (adString F.braiding i j n)

@[simp] theorem SkewFamily.string_zero (i j : ι) : F.string i j 0 = F.x j :=
  FreeAlgebra.lift_ι_apply F.x j

/-- The next string is a braided commutator. -/
theorem SkewFamily.string_succ (i j : ι) (n : ℕ) : F.string i j (n + 1) =
    F.x i * F.string i j n -
      (F.braiding i i ^ n * F.braiding i j) • (F.string i j n * F.x i) := by
  simp [SkewFamily.string, adString, adL_apply, scaleHom_adString]

/-- The group acts on strings by characters. -/
theorem SkewFamily.group_mul_string (a : Γ) (i j : ι) (n : ℕ) : F.group a * F.string i j n =
    ((F.χ i a : k) ^ n * F.χ j a) • (F.string i j n * F.group a) := by
  induction n with
  | zero => simp [F.group_mul_x]
  | succ n ih =>
    simp only [string_succ, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      ← mul_assoc, F.group_mul_x, ih]
    simp only [mul_assoc, F.group_mul_x, ih, mul_smul_comm, smul_smul]
    congr 2 <;> ring

/-- A power of a member under the group. -/
theorem SkewFamily.group_mul_x_pow (a : Γ) (i : ι) (r : ℕ) :
    F.group a * F.x i ^ r = (F.χ i a : k) ^ r • (F.x i ^ r * F.group a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (F.x i), ← mul_assoc, ih, smul_mul_assoc, mul_assoc, F.group_mul_x,
      mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]

namespace GaussBinomial

open Finset

variable {R : Type*} [CommRing R]

/-- The Gaussian binomial coefficient `[n choose k]_q` in a commutative ring, defined by the
`q`-Pascal rule `[n+1, k+1] = [n, k] + q^(k+1) [n, k+1]`. -/
def coeff (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => coeff q n k + q ^ (k + 1) * coeff q n (k + 1)

/-- `[n choose 0]_q = 1`. -/
theorem coeff_zero_right (q : R) (n : ℕ) : coeff q n 0 = 1 := by
  cases n <;> rfl

attribute [local simp] coeff_zero_right

/-- `[0 choose k+1]_q = 0`. -/
theorem coeff_zero_succ (q : R) (k : ℕ) : coeff q 0 (k + 1) = 0 := rfl

attribute [local simp] coeff_zero_succ

/-- The `q`-Pascal rule that defines the Gaussian binomial coefficients. -/
theorem coeff_succ_succ (q : R) (n k : ℕ) :
    coeff q (n + 1) (k + 1) = coeff q n k + q ^ (k + 1) * coeff q n (k + 1) := rfl

/-- `[n choose k]_q = 0` for `n < k`. -/
theorem coeff_eq_zero_of_lt (q : R) : ∀ {n k : ℕ}, n < k → coeff q n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    rw [coeff_succ_succ, coeff_eq_zero_of_lt q h1, coeff_eq_zero_of_lt q (Nat.lt_succ_of_lt h1)]
    simp

/-- `[n choose n]_q = 1`. -/
theorem coeff_self (q : R) : ∀ n : ℕ, coeff q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [coeff_succ_succ, coeff_self q n, coeff_eq_zero_of_lt q (Nat.lt_succ_self n)]
    simp

attribute [local simp] coeff_self

/-- The second `q`-Pascal rule, `[n+1, k+1] = q^(n-k) [n, k] + [n, k+1]` for `k ≤ n`. -/
theorem coeff_succ_succ' (q : R) (n : ℕ) : ∀ k : ℕ, k ≤ n →
    coeff q (n + 1) (k + 1) = q ^ (n - k) * coeff q n k + coeff q n (k + 1) := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      have e1 : coeff q (m + 1 + 1) 1 = 1 + q * coeff q (m + 1) 1 := by
        have := coeff_succ_succ q (m + 1) 0
        simpa using this
      have e2 : coeff q (m + 1) 1 = 1 + q * coeff q m 1 := by
        have := coeff_succ_succ q m 0
        simpa using this
      have e3 : coeff q (m + 1) 1 = q ^ m + coeff q m 1 := by
        have := ih 0 (Nat.zero_le m)
        simpa using this
      simp only [zero_add, Nat.sub_zero, coeff_zero_right, mul_one]
      rw [e1]
      linear_combination (-1 : R) * e2 + q * e3
    | succ j =>
      have hj : j ≤ m := Nat.le_of_succ_le_succ hk
      have ea : coeff q (m + 1 + 1) (j + 1 + 1)
          = coeff q (m + 1) (j + 1) + q ^ (j + 1 + 1) * coeff q (m + 1) (j + 1 + 1) :=
        coeff_succ_succ q (m + 1) (j + 1)
      have eb : coeff q (m + 1) (j + 1) = coeff q m j + q ^ (j + 1) * coeff q m (j + 1) :=
        coeff_succ_succ q m j
      have ec : coeff q (m + 1) (j + 1 + 1)
          = coeff q m (j + 1) + q ^ (j + 1 + 1) * coeff q m (j + 1 + 1) :=
        coeff_succ_succ q m (j + 1)
      have i2 : coeff q (m + 1) (j + 1) = q ^ (m - j) * coeff q m j + coeff q m (j + 1) :=
        ih j hj
      rw [show m + 1 - (j + 1) = m - j by omega]
      rcases Nat.lt_or_ge j m with hlt | hge
      · have i1 : coeff q (m + 1) (j + 1 + 1)
            = q ^ (m - (j + 1)) * coeff q m (j + 1) + coeff q m (j + 1 + 1) :=
          ih (j + 1) hlt
        obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - (j + 1), by omega⟩
        rw [show j + 1 + d - (j + 1) = d by omega] at i1
        rw [show j + 1 + d - j = d + 1 by omega] at i2 ⊢
        linear_combination ea + i2 + q ^ (j + 1 + 1) * i1 - q ^ (d + 1) * eb - ec
      · obtain rfl : j = m := le_antisymm hj hge
        have z1 : coeff q j (j + 1) = 0 := coeff_eq_zero_of_lt q (by omega)
        have z2 : coeff q (j + 1) (j + 1 + 1) = 0 := coeff_eq_zero_of_lt q (by omega)
        rw [coeff_self, coeff_self, z2]
        simp

end GaussBinomial

/-- The coefficient of `x i ^ r * g i ^ (n - r) * g j ⊗ z (n - r)`. -/
def stringComulCoeff (q Q : k) (n r : ℕ) : k :=
  GaussBinomial.coeff q n r * ∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)

/-- The Pascal rule of the coefficients. -/
theorem stringComulCoeff_succ_succ (q Q : k) {n r : ℕ} (hr : r ≤ n) :
    stringComulCoeff q Q (n + 1) (r + 1) = (1 - q ^ (n + (n - r)) * Q) * stringComulCoeff q Q n r +
      q ^ (r + 1) * stringComulCoeff q Q n (r + 1) := by
  have e : ∏ l ∈ Finset.range (r + 1), (1 - q ^ (n + 1 - 1 - l) * Q) =
      (∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)) * (1 - q ^ n * Q) := by
    rw [Finset.prod_range_succ']
    simp [Nat.sub_sub, add_comm]
  simp only [stringComulCoeff, e, Finset.prod_range_succ]
  have h' := GaussBinomial.coeff_succ_succ' q n r hr
  rw [GaussBinomial.coeff_succ_succ] at h' ⊢
  rw [pow_add q n (n - r)]
  rcases hr.lt_or_eq with hlt | rfl
  · have hp : q ^ (r + 1) * q ^ (n - 1 - r) = q ^ n := by
      rw [← pow_add]; congr 1; omega
    linear_combination (-(q ^ n * Q) * ∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)) * h' +
      (GaussBinomial.coeff q n (r + 1) * (∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)) * Q) * hp
  · rw [GaussBinomial.coeff_eq_zero_of_lt q (Nat.lt_succ_self r), Nat.sub_self, pow_zero]
    ring

/-- The first coefficient is one. -/
theorem stringComulCoeff_zero_right (q Q : k) (n : ℕ) : stringComulCoeff q Q n 0 = 1 := by
  simp [stringComulCoeff, GaussBinomial.coeff_zero_right]

/-- **The coproduct of a string.** -/
theorem SkewFamily.comul_string (i j : ι) (n : ℕ) :
    comul (R := k) (F.string i j n) = F.string i j n ⊗ₜ 1 +
      ∑ r ∈ Finset.range (n + 1),
        stringComulCoeff (F.braiding i i) (F.braiding i j * F.braiding j i) n r •
          ((F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j)) ⊗ₜ F.string i j (n - r)) := by
  induction n with
  | zero => simp [stringComulCoeff_zero_right, F.comul_x]
  | succ n ih =>
    set q := F.braiding i i with hq
    set Q := F.braiding i j * F.braiding j i with hQ
    set μ := q ^ n * F.braiding i j with hμ
    have hχ : ∀ s, (F.χ i (F.g i ^ s * F.g j) : k) = q ^ s * F.braiding j i := fun s => by
      simp [hq, Datum.braiding]
    have hχ' : (F.χ i (F.g i) : k) = q := rfl
    let T := fun m r => (F.x i ^ r * F.group (F.g i ^ (m - r) * F.g j)) ⊗ₜ[k] F.string i j (m - r)
    have step : ∀ r ∈ Finset.range (n + 1),
        comul (R := k) (F.x i) * T n r - μ • (T n r * comul (R := k) (F.x i)) =
          (1 - q ^ (n + (n - r)) * Q) • T (n + 1) (r + 1) + q ^ r • T (n + 1) r := by
      intro r hr
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr
      have h1 : n + 1 - (r + 1) = n - r := by omega
      have h2 : n + 1 - r = n - r + 1 := by omega
      have hmul : F.group (F.g i) * (F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j)) =
          q ^ r • (F.x i ^ r * F.group (F.g i ^ (n - r + 1) * F.g j)) := by
        rw [← mul_assoc, F.group_mul_x_pow, smul_mul_assoc, mul_assoc, ← map_mul, hχ', pow_succ',
          mul_assoc]
      have hmul' : F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j) * F.x i =
          (q ^ (n - r) * F.braiding j i) •
            (F.x i ^ (r + 1) * F.group (F.g i ^ (n - r) * F.g j)) := by
        rw [mul_assoc, F.group_mul_x, hχ, mul_smul_comm, ← mul_assoc, pow_succ]
      have hmul'' : F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j) * F.group (F.g i) =
          F.x i ^ r * F.group (F.g i ^ (n - r + 1) * F.g j) := by
        rw [mul_assoc, ← map_mul, pow_succ' (F.g i), mul_comm (F.g i ^ (n - r) * F.g j), mul_assoc]
      have hμr : μ = q ^ r * (q ^ (n - r) * F.braiding i j) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
      simp only [T, h1, h2, F.comul_x, F.string_succ, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hmul, hmul', hmul'',
        TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add,
        smul_sub, smul_smul, sub_smul, one_smul, ← mul_assoc (F.x i) (F.x i ^ r), ← pow_succ']
      rw [← mul_assoc (q ^ r), ← pow_add, Nat.add_sub_cancel' hr, hQ, hμ]
      module
    have hz : comul (R := k) (F.x i) * (F.string i j n ⊗ₜ 1) -
        μ • ((F.string i j n ⊗ₜ 1) * comul (R := k) (F.x i)) = F.string i j (n + 1) ⊗ₜ 1 := by
      have hG : F.group (F.g i) * F.string i j n = μ • (F.string i j n * F.group (F.g i)) :=
        F.group_mul_string _ i j n
      simp only [F.comul_x, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, hG, TensorProduct.smul_tmul', smul_add, F.string_succ, TensorProduct.sub_tmul]
      rw [← hμ]
      abel
    conv_lhs => rw [F.string_succ]
    rw [map_sub, map_smul, Bialgebra.comul_mul, Bialgebra.comul_mul, ← hq, ← hμ, ih, mul_add,
      add_mul, smul_add, add_sub_add_comm, hz, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_congr rfl fun r hr => show _ = stringComulCoeff q Q n r •
      ((1 - q ^ (n + (n - r)) * Q) • T (n + 1) (r + 1) + q ^ r • T (n + 1) r) by
        rw [← step r hr, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm μ]]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib]
    change _ = ∑ r ∈ Finset.range (n + 1 + 1), stringComulCoeff q Q (n + 1) r • T (n + 1) r
    have hlast : stringComulCoeff q Q n (n + 1) = 0 := by
      simp [stringComulCoeff, GaussBinomial.coeff_eq_zero_of_lt q (Nat.lt_succ_self n)]
    have hB : ∑ r ∈ Finset.range (n + 1), (stringComulCoeff q Q n r * q ^ r) • T (n + 1) r =
        T (n + 1) 0 + ∑ r ∈ Finset.range (n + 1),
          (q ^ (r + 1) * stringComulCoeff q Q n (r + 1)) • T (n + 1) (r + 1) := by
      have := Finset.sum_range_succ'
        (fun r => (stringComulCoeff q Q n r * q ^ r) • T (n + 1) r) (n + 1)
      rw [Finset.sum_range_succ _ (n + 1), hlast, zero_mul, zero_smul, add_zero] at this
      rw [this, pow_zero, mul_one, stringComulCoeff_zero_right, one_smul, add_comm]
      simp only [mul_comm (stringComulCoeff q Q n _)]
    rw [hB, Finset.sum_range_succ' _ (n + 1), stringComulCoeff_zero_right, one_smul,
      add_left_comm, ← Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [stringComulCoeff_succ_succ q Q (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)),
      mul_comm (1 - _) (stringComulCoeff q Q n r), add_smul]

/-- **A skew primitive string.**  The string of length `n + 1` is skew primitive when
`q i i ^ n * (q i j * q j i) = 1`. -/
theorem SkewFamily.comul_string_of_edge {i j : ι} {n : ℕ}
    (h : F.braiding i i ^ n * (F.braiding i j * F.braiding j i) = 1) :
    comul (R := k) (F.string i j (n + 1)) = F.string i j (n + 1) ⊗ₜ 1 +
      F.group (F.g i ^ (n + 1) * F.g j) ⊗ₜ F.string i j (n + 1) := by
  rw [F.comul_string, Finset.sum_range_succ', Finset.sum_eq_zero fun r _ => ?_,
    stringComulCoeff_zero_right]
  · simp
  · rw [stringComulCoeff, Finset.prod_range_succ']
    simp [h]

end CatLib.HopfCohomology.Pointed
