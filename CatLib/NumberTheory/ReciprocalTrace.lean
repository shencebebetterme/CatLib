/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:50:49 +08:00
-/
module

public import CatLib.NumberTheory.AbsoluteNorm
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Trace.Basic

/-! # Integral reciprocal power traces of indivisible d-numbers -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Polynomial IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {x : ℂ}

theorem denominator {a : ℚ} {k : ℕ} (h : IsIntegral ℤ x)
    (ha : IsIntegral ℤ ((a:ℂ) * x ^ k)) : a.den ^ degree x ∣ absNorm x ^ k := by
  let K := ℚ⟮x⟯
  let := adjoin.finiteDimensional (h.tower_top (A := ℚ))
  let y := AdjoinSimple.gen ℚ x
  have i : IsIntegral ℤ ((algebraMap ℚ K a) * y ^ k) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [map_mul,map_pow,← IsScalarTower.algebraMap_apply]
    exact ha
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (z : ℚ) = Algebra.norm ℚ ((algebraMap ℚ K a) * y ^ k) :=
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ i)
  obtain ⟨b,hb⟩ : ∃ b : ℤ, (b:ℚ) = Algebra.norm ℚ y :=
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ
      ((isIntegral_algebraMap_iff (B := ℂ)).mp (show IsIntegral ℤ (algebraMap K ℂ y) from h)))
  have bb : b.natAbs = absNorm x := by
    have eq := norm_gen h
    rw [← hb,map_intCast,Complex.norm_intCast] at eq
    have i : |b| = (absNorm x:ℤ) := by exact_mod_cast eq
    rw [← Int.natCast_inj,Int.natCast_natAbs]
    exact i
  have frac : a = (a.num:ℚ)/a.den := (Rat.num_div_den _).symm
  rw [map_mul,Algebra.norm_algebraMap,map_pow,← hb,← degree_finrank h,frac,
    div_pow,div_mul_eq_mul_div] at hz
  have e : z * (a.den:ℤ) ^ degree x = a.num ^ degree x * b ^ k := by
    exact_mod_cast (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr a.den_pos.ne') :
      (a.den:ℚ)^degree x ≠ 0)).mp hz
  have d : (a.den:ℤ) ^ degree x ∣ a.num ^ degree x * b ^ k := e ▸ dvd_mul_left _ _
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_pow,
    Int.natAbs_natCast,bb] at d
  exact (a.reduced.symm.pow_left _ |>.pow_right _).dvd_of_dvd_mul_left d

def SmallPowers (x : ℂ) (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → k * (absNorm x).factorization p < degree x

theorem norm_ne (h : IsIntegral ℤ x) (ne : x ≠ 0) : absNorm x ≠ 0 := by
  unfold absNorm
  have e := minpoly.coeff_zero_ne_zero (h.tower_top (A := ℚ)) ne
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h,coeff_map] at e
  exact Int.natAbs_ne_zero.mpr fun he => e (by rw [he,map_zero])

theorem integral_multiplier {k : ℕ} (h : IsIntegral ℤ x) (ne : x ≠ 0)
    (small : SmallPowers x k) {a : ℚ} (ha : IsIntegral ℤ ((a:ℂ)*x^k)) :
    ∃ z : ℤ, (z:ℂ) = (a:ℂ) := by
  suffices a.den = 1 from ⟨a.num,by exact_mod_cast (Rat.den_eq_one_iff a).mp this⟩
  by_contra bad
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd bad
  have e := (hp.pow_dvd_iff_le_factorization (pow_ne_zero k (norm_ne h ne))).mp
    ((pow_dvd_pow_of_dvd d _).trans (denominator h ha))
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
  exact (small p hp).not_ge e

theorem trace_integral {k : ℕ} (h : IsDNumber x) (ne : x ≠ 0)
    (small : SmallPowers x k) [FiniteDimensional ℚ ℚ⟮x⟯] :
    ∃ z : ℤ, (∑ φ : ℚ⟮x⟯ →ₐ[ℚ] ℂ, (φ (AdjoinSimple.gen ℚ x))⁻¹ ^ k) = (z:ℂ) := by
  let a := Algebra.trace ℚ ℚ⟮x⟯ ((AdjoinSimple.gen ℚ x)⁻¹ ^ k)
  have e : (a:ℂ) = ∑ φ : ℚ⟮x⟯ →ₐ[ℚ] ℂ, (φ (AdjoinSimple.gen ℚ x))⁻¹ ^ k := by
    change algebraMap ℚ ℂ a = _
    unfold a
    rw [trace_eq_sum_embeddings ℂ]
    simp
  rw [← e]
  suffices IsIntegral ℤ ((a:ℂ) * x^k) by
    obtain ⟨z,hz⟩ := integral_multiplier h.choose ne small this
    exact ⟨z,hz.symm⟩
  rw [e,Finset.sum_mul]
  apply IsIntegral.sum
  intro φ _
  obtain ⟨σ,hs⟩ := extend_complex_embedding ℚ⟮x⟯ φ
  rw [← hs,← mul_pow,mul_comm,← div_eq_mul_inv]
  exact ((isDNumber_iff_integral_ratios h.choose).mp h σ).pow k

theorem divides_nat_iff (h : IsDNumber x) {m : ℕ} (hm : m ≠ 0) :
    IsIntegral ℤ (x / (m:ℂ)) ↔ m ^ degree x ∣ absNorm x := by
  have md : IsDNumber (m:ℂ) := by
    apply (isDNumber_iff_integral_ratios (isIntegral_natCast m : IsIntegral ℤ (m:ℂ))).mpr
    intro σ
    rw [map_natCast,div_self (by exact_mod_cast hm)]
    exact isIntegral_one
  have min : minpoly ℤ (m:ℂ) = X - C (m:ℤ) := by
    simpa using (minpoly.eq_X_sub_C_of_algebraMap_inj (m:ℤ) (Int.cast_injective (α := ℂ)))
  rw [isIntegral_div_iff_dNumber_norm_dvd h md (by exact_mod_cast hm),min,natDegree_X_sub_C]
  simp [degree,absNorm]

theorem indivisible_iff (h : IsDNumber x) (ne : x ≠ 0) :
    (∀ m : ℕ, 2 ≤ m → ¬IsIntegral ℤ (x / (m:ℂ))) ↔ SmallPowers x 1 := by
  constructor
  · intro a p hp
    have e := a p hp.two_le
    rw [divides_nat_iff h hp.ne_zero,hp.pow_dvd_iff_le_factorization (norm_ne h.choose ne)] at e
    simpa using e
  · intro a m hm b
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have v := (hp.pow_dvd_iff_le_factorization (norm_ne h.choose ne)).mp
      ((pow_dvd_pow_of_dvd d _).trans ((divides_nat_iff h (by omega : m ≠ 0)).mp b))
    exact (show (absNorm x).factorization p < degree x by simpa using a p hp).not_ge v

end CatLib.Codegree
