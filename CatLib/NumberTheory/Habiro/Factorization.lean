/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Basic
public import CatLib.NumberTheory.Cyclotomic.Congruence

/-! # Exact cyclotomic factorization of the finite q-Pochhammer symbol
-/

@[expose] public section
noncomputable section
namespace CatLib

open Polynomial

/-- `(q)_N = (-1)^N ∏_{1 ≤ d ≤ N} Φ_d ^ ⌊N/d⌋`. -/
theorem qPochhammer_eq_prod_cyclotomic_pow (R : Type*) [CommRing R] (N : ℕ) :
    qPochhammer (X : R[X]) N = (-1) ^ N * ∏ d ∈ Finset.Icc 1 N, cyclotomic d R ^ (N / d) := by
  rw [qPochhammer_eq_neg_one_pow_mul_prod]
  congr 1
  have h1 : ∀ i ∈ Finset.range N, ((X : R[X]) ^ (i + 1) - 1) =
      ∏ d ∈ (i + 1).divisors, cyclotomic d R := fun i _ =>
    (prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos i) R).symm
  rw [Finset.prod_congr rfl h1,
    Finset.prod_comm' (s' := fun d => (Finset.range N).filter fun i => d ∣ i + 1)
      (t' := Finset.Icc 1 N)]
  · refine Finset.prod_congr rfl fun d _ => ?_
    rw [Finset.prod_const, Nat.card_multiples]
  · intro i d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hd, -⟩
      exact ⟨⟨hi, hd⟩, Nat.pos_of_dvd_of_pos hd (Nat.succ_pos i),
        (Nat.le_of_dvd (Nat.succ_pos i) hd).trans hi⟩
    · rintro ⟨⟨hi, hd⟩, -⟩
      exact ⟨hi, hd, Nat.succ_ne_zero i⟩

/-- `Φ_d ^ j` divides `(q)_N` as soon as `j * d ≤ N`. -/
theorem cyclotomic_pow_dvd_qPochhammer {R : Type*} [CommRing R] {d j N : ℕ} (hd : 0 < d) (h : j * d ≤ N) :
    cyclotomic d R ^ j ∣ qPochhammer (X : R[X]) N := by
  rw [qPochhammer_eq_prod_cyclotomic_pow]
  refine Dvd.dvd.mul_left ?_ _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hdN : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hd, (Nat.le_mul_of_pos_left d hj).trans h⟩
  exact (pow_dvd_pow _ ((Nat.le_div_iff_mul_le hd).mpr h)).trans (Finset.dvd_prod_of_mem _ hdN)

/-- A polynomial divisible by `Φ_d ^ ⌊N/d⌋` for every `1 ≤ d ≤ N` is divisible by `(q)_N`. -/
theorem qPochhammer_dvd_of_cyclotomic_pow_dvd {N : ℕ} {P : ℤ[X]}
    (h : ∀ d ∈ Finset.Icc 1 N, cyclotomic d ℤ ^ (N / d) ∣ P) : qPochhammer (X : ℤ[X]) N ∣ P := by
  rw [qPochhammer_eq_prod_cyclotomic_pow]
  have hu : IsUnit ((-1 : ℤ[X]) ^ N) := (isUnit_one.neg).pow N
  rw [hu.mul_left_dvd]
  refine Finset.prod_dvd_of_isRelPrime (fun d hd e he hde => ?_) h
  exact (isRelPrime_cyclotomic (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 hde).pow

end CatLib
