/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:48:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SerreSum
public import Mathlib.Algebra.Algebra.Opposite

/-! # Stability of the quantum Serre ideal under the antipode

In the opposite algebra the order of each product is reversed. Moving
the toral factors to the right changes the bracket parameter to its
inverse. On the complete symmetric string this gives the same polynomial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]
open MulOpposite

variable (q : kˣ) (a : ℤ) (x y t s : R)

theorem adString_smul (r u : k) (n : ℕ) :
    adString q a (r • x) (u • y) n = (r ^ n * u) • adString q a x y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [adString_succ, ih, adString_succ, bracket, bracket]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, pow_succ]
    congr 2 <;> ring

private lemma torus_mul (n : ℕ)
    (hx : t * x = weight q 2 • (x * t)) (hs : s * x = weight q a • (x * s)) :
    (t ^ n * s) * x = weight q (a + 2 * n) • (x * (t ^ n * s)) := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [pow_succ', mul_assoc t, mul_assoc t, ih, mul_smul_comm, ← mul_assoc t,
      hx, smul_mul_assoc, smul_smul, mul_assoc x, ← weight_add]
    push_cast
    rw [show a + 2 * n + 2 = a + 2 * (n + 1) by ring]

private lemma op_step (d : ℤ) (z g : R)
    (ht : Commute t g)
    (hz : t * z = weight q⁻¹ d • (z * t))
    (hg : g * x = weight q⁻¹ d • (x * g)) :
    unop (bracket (weight q d) (op (-(x * t))) (op (-(z * g)))) =
      -(bracket (weight q⁻¹ d) x z * (t * g)) := by
  simp only [bracket, unop_sub, unop_mul, unop_op, unop_smul, neg_mul_neg]
  have e₁ : z * g * (x * t) = weight q⁻¹ d • (z * x * (t * g)) := by
    rw [← mul_assoc, mul_assoc z, hg, mul_smul_comm, smul_mul_assoc, ← mul_assoc z,
      mul_assoc, ← ht.eq]
  have e₂ : x * t * (z * g) = weight q⁻¹ d • (x * z * (t * g)) := by
    rw [← mul_assoc, mul_assoc x, hz, mul_smul_comm, smul_mul_assoc, ← mul_assoc x, mul_assoc]
  rw [e₁, e₂, smul_smul, weight_inv, ← weight_add, add_neg_cancel, weight_zero,
    one_smul, sub_mul, smul_mul_assoc, neg_sub]

theorem unop_adString (ht : Commute t s)
    (hx : t * x = weight q⁻¹ 2 • (x * t))
    (hy : t * y = weight q⁻¹ a • (y * t))
    (hs : s * x = weight q⁻¹ a • (x * s)) (n : ℕ) :
    unop (adString q a (op (-(x * t))) (op (-(y * s))) n) =
      -(adString q⁻¹ a x y n * (t ^ n * s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := congrArg op ih
    rw [op_unop] at e
    rw [adString_succ, e, adString_succ, pow_succ', mul_assoc t]
    exact op_step q x t _ _ _ ((Commute.refl t).pow_right n |>.mul_right ht)
      (weight_adString q⁻¹ hx hy n) (torus_mul q⁻¹ a x t s n hx hs)

variable (m : ℕ) (ht : Commute t s)
    (hx : t * x = weight q⁻¹ 2 • (x * t))
    (hy : t * y = weight q⁻¹ (-(m : ℤ)) • (y * t))
    (hs : s * x = weight q⁻¹ (-(m : ℤ)) • (x * s))

include ht hx hy hs

/-- Applying the positive antipode to a Serre polynomial. -/
theorem unop_serre :
    unop (serre q m (op (-(x * t))) (op (-(y * s)))) =
      -(serre q m x y * (t ^ (m + 1) * s)) := by
  rw [← serre_inv q x y m]
  exact unop_adString q _ x y t s ht hx hy hs _

theorem serre_antipode (h : serre q m x y = 0) :
    serre q m (op (-(x * t))) (op (-(y * s))) = 0 := by
  apply unop_injective
  rw [unop_serre q x y t s m ht hx hy hs, h, zero_mul, neg_zero, unop_zero]

/-- In the negative antipode the toral factors are on the left. -/
theorem serre_antipode_left (r : k) (hr : s * y = r • (y * s)) (h : serre q m x y = 0) :
    serre q m (op (-(t * x))) (op (-(s * y))) = 0 := by
  have e := serre_antipode q x y t s m ht hx hy hs h
  rw [hx, hr, ← smul_neg, ← smul_neg, op_smul, op_smul]
  unfold serre at e ⊢
  rw [adString_smul, e, smul_zero]

end CatLib.QuantumGroup
