/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:45:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Serre

/-! # Cancellation of mixed terms in a quantum Serre relation

Expand the second input by linearity. For each summand choose the order
of the bracket parameters which makes the other generator cancel at every
step. This proves the coproduct identity without dividing by quantum
integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

variable (q : kˣ) {x y w : R}

theorem weight_swap {a : ℤ} (h : x * y = weight q a • (y * x)) :
    y * x = weight q⁻¹ a • (x * y) := by
  rw [h, weight_inv, smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]

theorem weight_mul {a b : ℤ} (hx : w * x = weight q a • (x * w))
    (hy : w * y = weight q b • (y * w)) :
    w * (x * y) = weight q (a + b) • (x * y * w) := by
  rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul,
    weight_add, mul_assoc]

theorem weight_bracket {a b : ℤ} (hx : w * x = weight q a • (x * w))
    (hy : w * y = weight q b • (y * w)) (t : k) :
    w * bracket t x y = weight q (a + b) • (bracket t x y * w) := by
  rw [bracket, mul_sub, mul_smul_comm, weight_mul q hx hy, weight_mul q hy hx, add_comm b a,
    sub_mul, smul_mul_assoc, smul_sub, smul_comm t]

theorem weight_adString {a : ℤ} (hx : w * x = weight q 2 • (x * w))
    (hy : w * y = weight q a • (y * w)) (n : ℕ) :
    w * adString q a x y n = weight q (a + 2 * n) • (adString q a x y n * w) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [adString_succ, weight_bracket q hx ih]
    push_cast
    rw [show (2 : ℤ) + (a + 2 * n) = a + 2 * (n + 1) by ring]

theorem adString_drop {a : ℤ} (hx : w * x = weight q 2 • (x * w))
    (hy : w * y = weight q a • (y * w)) (n : ℕ) :
    adString q a (w + x) y n = adString q a x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adString_succ, ih, adString_succ, bracket, bracket, add_mul, mul_add,
      smul_add, weight_adString q hx hy]
    abel

/-- A pair of quantum Serre relations adds when the cross terms have the
weights prescribed by a symmetrizable Cartan matrix. -/
theorem serre_sum (m : ℕ) {x₁ x₂ y₁ y₂ : R}
    (hxx : x₁ * x₂ = weight q 2 • (x₂ * x₁))
    (hxy : x₁ * y₂ = weight q (-(m : ℤ)) • (y₂ * x₁))
    (hyx : y₁ * x₂ = weight q (-(m : ℤ)) • (x₂ * y₁)) :
    serre q m (x₁ + x₂) (y₁ + y₂) = serre q m x₁ y₁ + serre q m x₂ y₂ := by
  have h₁ : serre q m (x₁ + x₂) y₁ = serre q m x₁ y₁ := by
    rw [← serre_inv q, ← serre_inv q x₁ y₁ m, add_comm]
    exact adString_drop q⁻¹ (weight_swap q hxx) (weight_swap q hyx) _
  exact (adString_add q _ _ _ _ _).trans
    (congrArg₂ (· + ·) h₁ (adString_drop q hxx hxy _))

end CatLib.QuantumGroup
