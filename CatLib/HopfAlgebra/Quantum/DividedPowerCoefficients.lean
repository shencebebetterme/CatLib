/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:42:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Generic and integral coefficients for Lusztig's form

We use the fraction field of the Laurent ring `ℤ[v,v⁻¹]` for `ℚ(v)`.
No quantum factorial vanishes in the fraction field. Gaussian binomials
lift to the Laurent ring by Pascal's recurrence, allowing specialization
even when their factorial quotients would be undefined.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial
set_option backward.isDefEq.respectTransparency false

abbrev Coeff := LaurentPolynomial ℤ
abbrev Frac := FractionRing Coeff

/-- The indeterminate viewed as a unit of the rational function field. -/
def v : Fracˣ := Units.map (algebraMap Coeff Frac) (isUnit_T (R := ℤ) 1).unit

theorem generic_weight (a : ℤ) : algebraMap Coeff Frac (T a) = weight v a := by
  have hv : (v : Frac) = algebraMap Coeff Frac (T 1) := rfl
  rw [weight_eq, hv]
  by_cases ha : 0 ≤ a
  · lift a to ℕ using ha
    rw [zpow_natCast, ← map_pow, T_pow, mul_one]
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge ha)
  rw [zpow_neg, zpow_natCast, ← map_pow, T_pow, mul_one]
  apply (mul_eq_one_iff_eq_inv₀ ((isUnit_T _).map (algebraMap Coeff Frac)).ne_zero).mp
  rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]

theorem v_pow_ne_one {n : ℕ} (hn : 0 < n) : (v : Frac) ^ n ≠ 1 := by
  intro he
  rw [← zpow_natCast, ← weight_eq, ← generic_weight, ← map_one (algebraMap Coeff Frac)] at he
  have h := IsFractionRing.injective Coeff Frac he
  rw [← T_zero] at h
  have h₀ := congrArg (fun f : Coeff => f.coeff 0) h
  simp [Nat.ne_of_gt hn] at h₀

theorem v_pow_ne_inv {d : ℕ} (hd : 0 < d) :
    ((v ^ d : Fracˣ) : Frac) ≠ ((v ^ d : Fracˣ) : Frac)⁻¹ := by
  rw [Units.val_pow_eq_pow_val]
  intro he
  exact v_pow_ne_one (Nat.add_pos_left hd d) (by
    rw [pow_add, mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ v.ne_zero)]
    exact he)

theorem integer_ne_zero {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    quantumInteger Frac (v ^ d) n ≠ 0 := by
  apply div_ne_zero _ (sub_ne_zero.mpr (v_pow_ne_inv hd))
  rw [sub_ne_zero, zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, ← pow_mul]
  exact v_pow_ne_inv (Nat.mul_pos hd hn)

theorem factorial_ne_zero {d : ℕ} (hd : 0 < d) (n : ℕ) :
    quantumFactorial (v ^ d) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => exact mul_ne_zero ih (integer_ne_zero hd (Nat.succ_pos _))

variable {k ι : Type*} [Field k]

/-- Keep the Cartan data and replace the scalar parameter by an indeterminate. -/
def generic (D : Datum k ι) : Datum Frac ι where
  A := D.A
  diag := D.diag
  offDiag_nonpos := D.offDiag_nonpos
  d := D.d
  pos := D.pos
  symm := D.symm
  q := v
  admissible i := v_pow_ne_inv (D.pos i)

/-- Evaluation of Laurent polynomials at any nonzero parameter. -/
def eval (q : kˣ) : Coeff →+* k := eval₂ (Int.castRingHom k) q

theorem eval_weight (q : kˣ) (a : ℤ) : eval q (T a) = weight q a :=
  eval₂_T _ _ _

/-- The symmetric Gaussian binomial at parameter `v^d`, integrally. -/
def gaussian (d : ℕ) : ℕ → ℕ → Coeff
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, r+1 => T (d * (-(r + 1 : ℤ))) * gaussian d n (r+1) +
      T (d * ((n : ℤ) - r)) * gaussian d n r

theorem map_local_weight (φ : Coeff →+* k) (q : kˣ)
    (h : ∀ a, φ (T a) = weight q a) (d : ℕ) (a : ℤ) :
    φ (T (d*a)) = weight (q ^ d) a := by
  rw [h, weight, weight, zpow_mul, zpow_natCast]

theorem map_gaussian (φ : Coeff →+* k) (q : kˣ)
    (h : ∀ a, φ (T a) = weight q a) (d n r : ℕ) :
    φ (gaussian d n r) = quantumChoose (q ^ d) n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [gaussian, quantumChoose]
  | succ n ih =>
    cases r with
    | zero => simp [gaussian]
    | succ r =>
      rw [gaussian, map_add, map_mul, map_mul, map_local_weight φ q h, map_local_weight φ q h,
        ih, ih, quantumChoose_succ]

theorem quantumInteger_one (D : Datum k ι) (i : ι) :
    quantumInteger k (D.param i) 1 = 1 := by
  rw [quantumInteger, zpow_one, zpow_neg, zpow_one]
  exact div_self (sub_ne_zero.mpr (D.admissible i))

theorem choose_one (D : Datum k ι) (i : ι) (n : ℕ) :
    quantumChoose (D.param i) n 1 = quantumInteger k (D.param i) n := by
  induction n with
  | zero => simp [quantumInteger, quantumChoose]
  | succ n ih =>
    rw [quantumChoose_succ, ih, quantumChoose_zero, Nat.cast_succ, quantumInteger_add,
      quantumInteger_one, Nat.cast_zero, sub_zero, zero_add]

end CatLib.QuantumGroup.Lusztig
