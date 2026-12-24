/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:29:20 +08:00
-/
module

public import CatLib.NumberTheory.PowerBounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Rational powers and a common algebraic denominator

An algebraic integer remains integral after a nonnegative rational
power. Conversely, if the powers of an element of a characteristic
zero field have a common nonzero algebraic denominator, it is integral.
-/

@[expose] public section
namespace CatLib
open scoped ComplexOrder

theorem integral_of_scaled_powers {F : Type*} [Field F] [CharZero F] {x a : F}
    (ha : a ≠ 0) (alg : IsAlgebraic ℤ a)
    (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ (a * x ^ n)) : IsIntegral ℤ x := by
  obtain ⟨m,hm,inv⟩ := alg.inv.exists_integral_multiple
  apply Frobenius.isIntegral_of_integral_natCast_mul_pow x (m.natAbs ^ 2)
    (pow_pos (Int.natAbs_pos.mpr hm) _)
  intro n hn
  have e := (inv.mul (h n hn)).zsmul m
  have eq : ((m.natAbs ^ 2 : ℕ) : F) = (m : F) ^ 2 := by
    simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using
      congrArg (fun n : ℤ => (n : F)) (Int.natAbs_sq m)
  rw [eq]
  rw [zsmul_eq_mul,zsmul_eq_mul,mul_assoc (m : F) a⁻¹,inv_mul_cancel_left₀ ha,
    ← mul_assoc,← sq] at e
  exact e

theorem integral_rational_power {x : ℂ} (hx : IsIntegral ℤ x) {s : ℚ} (hs : 0 ≤ s) :
    IsIntegral ℤ (x ^ (s : ℂ)) := by
  have e : (s : ℂ) * (s.den : ℂ) = (s.num.toNat : ℂ) := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr s.den_ne_zero)]
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hs)).symm
  apply IsIntegral.of_pow s.den_pos
  rw [← Complex.cpow_mul_nat,e,Complex.cpow_natCast]
  exact hx.pow _

theorem positive_mul_cpow {a b : ℂ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    (a*b)^s = a^s*b^s := by
  have e {x : ℂ} (h : 0 < x) : (x.re : ℂ) = x := Complex.ext rfl (Complex.pos_iff.mp h).2
  rw [← e ha,← e hb]
  exact Complex.mul_cpow_ofReal_nonneg (Complex.pos_iff.mp ha).1.le (Complex.pos_iff.mp hb).1.le s

theorem positive_div_cpow {a b : ℂ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    (a/b)^s = a^s/b^s := by
  have e {x : ℂ} (h : 0 < x) : (x.re : ℂ) = x := Complex.ext rfl (Complex.pos_iff.mp h).2
  rw [← e ha,← e hb]
  exact Complex.div_cpow_ofReal_nonneg (Complex.pos_iff.mp ha).1.le (Complex.pos_iff.mp hb).1.le s

end CatLib
