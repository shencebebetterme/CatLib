/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:41:46 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Fusion

/-! # The twist spectrum of G₂ at level four -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

def q : ℂ := Complex.exp (Real.pi / 24 * Complex.I)

theorem q_prim : IsPrimitiveRoot q 48 := by
  unfold q
  convert Complex.isPrimitiveRoot_exp 48 (by decide) using 2
  push_cast
  ring

theorem q24 : q ^ 24 = -1 := by
  rw [q, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  push_cast
  ring_nf

theorem qmod (n : ℕ) : q ^ n = q ^ (n % 48) := by
  conv => lhs; rw [← Nat.mod_add_div n 48, pow_add, pow_mul, q_prim.pow_eq_one, one_pow, mul_one]

def exponent (i : Label) : ℕ :=
  let a := i.val 0
  let b := i.val 1
  6*a^2 + 6*a*b + 2*b^2 + 18*a + 10*b

theorem casimir (i : Label) : i.casimir = (exponent i : ℝ) / 3 := by
  have a := i.vector_system 0
  have b := i.vector_system 1
  rw [Weight.casimir_eq_sum]
  norm_num [DynkinType.rank, Fin.sum_univ_two, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.G₂, Matrix.of_apply] at a b ⊢
  have h₀ : i.vector.val 0 = 2*(i.val 0 : ℝ) + i.val 1 := by linarith
  have h₁ : i.vector.val 1 = (i.val 0 : ℝ) + 2*i.val 1 / 3 := by linarith
  rw [h₀,h₁]
  unfold exponent
  push_cast
  ring

theorem twist_pow (i : Label) : i.twist = q ^ exponent i := by
  rw [Weight.twist, casimir, DynkinType.dualCoxeter_G₂, q, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem twist_eq_one_iff (a : Label) : a.twist = 1 ↔ a = empty ∨ a = extra := by
  rw [twist_pow,q_prim.pow_eq_one_iff_dvd]
  exact (show ∀ a : Label, 48 ∣ exponent a ↔ a = empty ∨ a = extra by decide +kernel) a

end CatLib.WZW.ExceptionalFour
