/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:22:35 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.Data.Nat.MaxPowDiv

/-! # The largest modulus with unit exponent dividing a given integer

Arithmetic input to Gannon–Schopieray, arXiv:1912.12260, §2.
The divisibility convention also works when no modulus has exponent
exactly n. It gives the same largest modulus whenever such a modulus exists.
-/

@[expose] public section
noncomputable section
namespace CatLib
open ArithmeticFunction

def carmichaelRoughBound (n : ℕ) := (3 ^ n - 1) * (2 ^ n - 1)

private theorem factor_dvd_of_carmichael {n m a : ℕ} (pos : 0 < m)
    (h : carmichael m ∣ n) (ha : 0 < a) (cop : a.Coprime m) : m ∣ a ^ n - 1 := by
  rw [carmichael_eq_exponent pos.ne', Monoid.exponent_dvd_iff_forall_pow_eq_one] at h
  have e := congrArg Units.val (h (ZMod.unitOfCoprime a cop))
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
    ← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff] at e
  exact (Nat.modEq_iff_dvd' (show 1 ≤ a^n from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ha.ne'))).mp e.symm

private theorem rough_dvd {n m : ℕ} (pos : 0 < m) (h : carmichael m ∣ n) :
    m ∣ carmichaelRoughBound n := by
  obtain ⟨a,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 2 (by decide)
  rw [eq] at h pos ⊢
  apply Nat.mul_dvd_mul
  · exact factor_dvd_of_carmichael (by positivity)
      ((carmichael_dvd (dvd_mul_right _ _)).trans h) (by decide)
      ((by decide : Nat.Coprime 3 2).pow_right a)
  · exact factor_dvd_of_carmichael (Nat.pos_of_ne_zero (right_ne_zero_of_mul pos.ne'))
      ((carmichael_dvd (dvd_mul_left _ _)).trans h) (by decide)
      (Nat.prime_two.coprime_iff_not_dvd.mpr hb)

def carmichaelModuli (n : ℕ) : Finset ℕ :=
  (Finset.range (carmichaelRoughBound n + 1)).filter fun m => 0 < m ∧ carmichael m ∣ n

/-- Maximum modulus f(n) in the divisibility convention. -/
def carmichaelBound (n : ℕ) : ℕ := (carmichaelModuli n).lcm id

theorem carmichaelBound_pos (n : ℕ) : 0 < carmichaelBound n :=
  by
    rw [carmichaelBound, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
    intro m hm
    exact (Finset.mem_filter.mp hm).2.1.ne'

theorem carmichael_bound_dvd (n : ℕ) : carmichael (carmichaelBound n) ∣ n := by
  rw [carmichaelBound, carmichael_finset_lcm]
  exact Finset.lcm_dvd fun _ hm => (Finset.mem_filter.mp hm).2.2

theorem dvd_carmichaelBound_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    m ∣ carmichaelBound n ↔ carmichael m ∣ n := by
  refine ⟨fun h => (carmichael_dvd h).trans (carmichael_bound_dvd n), fun h => ?_⟩
  have pos : 0 < carmichaelRoughBound n :=
    Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne'))
      (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne'))
  exact Finset.dvd_lcm (s := carmichaelModuli n) (f := id) (b := m) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos (rough_dvd hm h))), hm, h⟩)

theorem carmichael_bound_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : carmichael m = n) :
    carmichael (carmichaelBound n) = n :=
  Nat.dvd_antisymm (carmichael_bound_dvd n)
    ((dvd_of_eq h.symm).trans (carmichael_dvd ((dvd_carmichaelBound_iff hn hm).mpr (dvd_of_eq h))))

theorem three_dvd_carmichaelBound {n : ℕ} (hn : 0 < n) :
    3 ∣ carmichaelBound (2*n) := by
  rw [dvd_carmichaelBound_iff (by positivity) (by decide),
    carmichael_of_prime (by decide : Nat.Prime 3)]
  exact dvd_mul_right 2 n

/-- Bounding the powers of rational automorphisms on one root suffices. -/
theorem orderOf_dvd_carmichaelBound {z : ℂ} (hz : IsOfFinOrder z) {n : ℕ} (hn : 0 < n)
    (fix : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ ^ n) z = z) : orderOf z ∣ carmichaelBound n := by
  rw [dvd_carmichaelBound_iff hn hz.orderOf_pos, carmichael_eq_exponent hz.orderOf_pos.ne',
    Monoid.exponent_dvd_iff_forall_pow_eq_one]
  let : NeZero (orderOf z) := ⟨hz.orderOf_pos.ne'⟩
  intro u
  let a := (u : ZMod (orderOf z)).val
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism hz.orderOf_pos
    (ZMod.val_coe_unit_coprime u).symm
  have iter (k : ℕ) : (σ ^ k) z = z ^ (a ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hσ z (pow_orderOf_eq_one z),
        ← pow_mul, pow_succ' a]
  have eq : z ^ (a ^ n) = z ^ 1 := by rw [← iter, fix, pow_one]
  have mod := (hz.pow_eq_pow_iff_modEq).mp eq
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at mod
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  simpa only [a, ZMod.natCast_zmod_val] using mod

/-- A torsion number fixed by every squared automorphism is a 24th root. -/
theorem pow_twenty_four_of_squared_fixed {z : ℂ} (hz : IsOfFinOrder z)
    (fix : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (σ z) = z) : z ^ 24 = 1 := by
  have d := orderOf_dvd_carmichaelBound hz (by decide : 0 < 2)
    (fun σ => by rw [sq,AlgEquiv.mul_apply];exact fix σ)
  have e := (dvd_carmichaelBound_iff (by decide : 0 < 2) hz.orderOf_pos).mp d
  exact orderOf_dvd_iff_pow_eq_one.mp (rough_dvd hz.orderOf_pos e)

end CatLib
