/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:46:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SerreSum
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The skew-primitive quantum Serre polynomials (EGNO 5.7.2)

With Δ(Eᵢ) = Eᵢ ⊗ Kᵢ + 1 ⊗ Eᵢ the Serre polynomial has toral
coefficient Kᵢ^(1−aᵢⱼ) Kⱼ. Flipping the computation gives the formula
for the negative generators. Both hold before imposing Serre relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]
open TensorProduct

variable (q : kˣ) (x y t s : R)

theorem adString_tmul (a : ℤ) (n : ℕ) (ht : Commute t s) :
    adString q a (x ⊗ₜ[k] t) (y ⊗ₜ[k] s) n =
      adString q a x y n ⊗ₜ[k] (t ^ n * s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : t ^ n * s * t = t ^ (n + 1) * s := by
      rw [mul_assoc, ← ht.eq, ← mul_assoc, pow_succ]
    rw [adString_succ, ih, bracket, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, e, ← mul_assoc t, ← pow_succ', adString_succ,
      bracket, sub_tmul, smul_tmul']

variable (m : ℕ) (ht : Commute t s)
    (hx : t * x = weight q 2 • (x * t))
    (hy : t * y = weight q (-(m : ℤ)) • (y * t))
    (hs : s * x = weight q (-(m : ℤ)) • (x * s))

include ht hx hy hs

/-- Coproduct of the positive Serre polynomial. -/
theorem serre_coproduct :
    serre q m (x ⊗ₜ[k] t + 1 ⊗ₜ[k] x) (y ⊗ₜ[k] s + 1 ⊗ₜ[k] y) =
      serre q m x y ⊗ₜ[k] (t ^ (m + 1) * s) + 1 ⊗ₜ[k] serre q m x y := by
  refine (serre_sum q m ?_ ?_ ?_).trans ?_
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, hx, tmul_smul]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, hy, tmul_smul]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, hs, tmul_smul]
  · exact congrArg₂ (· + ·) (adString_tmul q x y t s _ _ ht)
      (map_serre q x y (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R) m).symm

/-- Coproduct of the negative Serre polynomial with t = Kᵢ⁻¹ and s = Kⱼ⁻¹. -/
theorem serre_coproduct_flip :
    serre q m (x ⊗ₜ[k] (1 : R) + t ⊗ₜ[k] x) (y ⊗ₜ[k] (1 : R) + s ⊗ₜ[k] y) =
      serre q m x y ⊗ₜ[k] (1 : R) + (t ^ (m + 1) * s) ⊗ₜ[k] serre q m x y := by
  let e := (Algebra.TensorProduct.comm k R R).toAlgHom
  have h := congrArg e (serre_coproduct q x y t s m ht hx hy hs)
  rw [map_serre, map_add, map_add, map_add] at h
  rw [add_comm, add_comm (y ⊗ₜ[k] (1 : R)), add_comm (serre q m x y ⊗ₜ[k] (1 : R))]
  exact h

end CatLib.QuantumGroup
