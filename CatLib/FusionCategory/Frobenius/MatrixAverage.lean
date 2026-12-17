/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:23:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CayleyAverage
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Averaging functions with a fixed determinant denominator

The linear functional is extended to all functions only to allow iterated
averaging. Invariance and denominator estimates are asserted on the
specified regular functions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open MvPolynomial Cayley
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev GL (d : ℕ) (K : Type*) [Field K] := (Matrix (Fin d) (Fin d) K)ˣ

variable {K : Type*} [Field K] {d n : ℕ}

theorem det_ne (g : GL d K) : g.val.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse g.val_inv

def fraction (d n : ℕ) : Poly (Fin d) K →ₗ[K] (GL d K → K) where
  toFun f g := value g.val f / g.val.det ^ n
  map_add' f h := funext fun g => by simp [add_div]
  map_smul' k f := funext fun g => by
    change value _ (k • f) / _ = k * (value _ f / _)
    rw [smul_eq_C_mul, map_mul, show value g.val (C k) = k from eval_C k, mul_div_assoc]

theorem fraction_apply (f : Poly (Fin d) K) (g : GL d K) :
    fraction d n f g = value g.val f / g.val.det ^ n := rfl

theorem fraction_D (d n : ℕ) : fraction d n (D (Fin d) K ^ n) = 1 := by
  funext g
  rw [fraction_apply, map_pow, value_D, div_self (pow_ne_zero n (det_ne g))]
  rfl

theorem fraction_mul (n m : ℕ) (f q : Poly (Fin d) K) :
    fraction d (n + m) (f * q) = fraction d n f * fraction d m q := by
  funext g
  simp [fraction_apply, map_mul, pow_add, div_mul_div_comm]

theorem fraction_translate (g : GL d K) (f : Poly (Fin d) K) :
    (fun h => fraction d n f (h * g)) =
      (g.val.det ^ n)⁻¹ • fraction d n (right g.val f) := by
  funext h
  simp only [fraction_apply, Pi.smul_apply, smul_eq_mul, value_right, Units.val_mul,
    Matrix.det_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
  simp only [mul_assoc, mul_comm]

variable [CharZero K]

theorem ker_fraction (d n : ℕ) : LinearMap.ker (fraction (K := K) d n) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have hd : D (Fin d) K ≠ 0 := by
    intro he
    have h := value_D (1 : Matrix (Fin d) (Fin d) K)
    simp [he] at h
  apply mul_left_cancel₀ hd
  apply MvPolynomial.funext
  intro x
  let A := Matrix.of fun i j => x (i, j)
  change value A _ = value A _
  rw [map_mul, value_D, mul_zero, map_zero]
  by_cases ha : A.det = 0
  · rw [ha, zero_mul]
  let g : GL d K := A.nonsingInvUnit (isUnit_iff_ne_zero.mpr ha)
  have he : value A f / A.det ^ n = 0 := congrFun hf g
  rw [(div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ ha), mul_zero]

def avg (d n : ℕ) : (GL d K → K) →ₗ[K] K :=
  (average d n).comp (fraction d n).leftInverse

theorem avg_fraction (f : Poly (Fin d) K) : avg d n (fraction d n f) = average d n f := by
  rw [avg, LinearMap.comp_apply, LinearMap.leftInverse_apply_of_inj (ker_fraction _ _)]

theorem avg_one (d n : ℕ) : avg (K := K) d n 1 = 1 := by
  rw [← fraction_D d n, avg_fraction, average_D]

theorem avg_translate (g : GL d K) (f : Poly (Fin d) K) :
    avg d n (fun h => fraction d n f (h * g)) = avg d n (fraction d n f) := by
  rw [fraction_translate, map_smul, avg_fraction, avg_fraction, average_right, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ (det_ne g))]

end CatLib.Frobenius.Reynolds
