/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:58:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectrumFrobenius
public import Mathlib.FieldTheory.Finite.Basic

/-! # Comparing virtual multiplicities after a common phase change -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open scoped ComplexConjugate

theorem scaled_power {u x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (h : IsIntegral ℤ (u * (x - y))) (n : ℕ) :
    IsIntegral ℤ (u * (x^n - y^n)) := by
  induction n with
  | zero => simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  | succ n ih =>
    convert (ih.mul hx).add (h.mul (hy.pow n)) using 1
    ring

theorem scaled_fermat {u : ℂ} {l : ℕ} (prime : l.Prime) (k : ℕ)
    (hl : IsIntegral ℤ (u * l)) (c : ℤ) :
    IsIntegral ℤ (u * ((c : ℂ)^(l^k) - c)) := by
  have dv : (l : ℤ) ∣ c^(l^k) - c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul]
      simpa only [sub_add_sub_cancel] using
        dvd_add (Int.prime_dvd_pow_self_sub prime (c^(l^k))) ih
  obtain ⟨m,hm⟩ := dv
  have e : (c : ℂ)^(l^k) - c = (l : ℂ) * m := by exact_mod_cast hm
  rw [e,← mul_assoc]
  exact hl.mul (isIntegral_intCast m)

/-- Pair two congruences with conjugate phases. Only one factor of the
common scale is needed, even if it is not integral. -/
theorem scaled_phase_pair {u t : ℂ} (ht : IsIntegral ℤ t) (unit : t * conj t = 1)
    (m n c d : ℤ)
    (left : IsIntegral ℤ (u * (m - t * c)))
    (right : IsIntegral ℤ (conj u * (n - t * d))) :
    IsIntegral ℤ (u * ((m : ℂ) * n - c * d)) := by
  have hr : IsIntegral ℤ (conj (conj u * (n - t * d))) :=
    right.map (starRingEnd ℂ).toIntAlgHom
  rw [map_mul,Complex.conj_conj,map_sub,map_mul,map_intCast,map_intCast] at hr
  convert (left.mul (isIntegral_intCast n)).add
    (hr.mul (ht.mul (isIntegral_intCast c))) using 1
  linear_combination (u * c * d) * unit

end CatLib.Frobenius.Tower
