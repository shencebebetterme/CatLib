/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:19:02 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Graph
public import CatLib.Modular.WZW.Twist
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Ribbon phases in the level-four A₃ alcove -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour

def q : ℂ := Complex.exp (Real.pi / 32 * Complex.I)

theorem q_prim : IsPrimitiveRoot q 64 := by
  unfold q
  convert Complex.isPrimitiveRoot_exp 64 (by decide) using 2
  push_cast
  ring

theorem q_ne : q ≠ 0 := q_prim.ne_zero (by decide)
theorem q32 : q ^ 32 = -1 := by
  rw [q, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  push_cast
  ring_nf

theorem qmod (n : ℕ) : q ^ n = q ^ (n % 64) := by
  conv => lhs; rw [← Nat.mod_add_div n 64, pow_add, pow_mul, q_prim.pow_eq_one, one_pow, mul_one]

def exponent (i : Label) : ℕ :=
  let a := i.val 0
  let b := i.val 1
  let c := i.val 2
  (a+2)*(3*a+2*b+c) + (b+2)*(2*a+4*b+2*c) + (c+2)*(a+2*b+3*c)

theorem casimir (i : Label) : i.casimir = (exponent i : ℝ) / 4 := by
  have a := i.vector_system 0
  have b := i.vector_system 1
  have c := i.vector_system 2
  rw [Weight.casimir_eq_sum]
  norm_num [DynkinType.rank, Fin.sum_univ_three, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.A, typeA, Matrix.of_apply] at a b c ⊢
  have h₀ : i.vector.val 0 = (3*(i.val 0 : ℝ) + 2*i.val 1 + i.val 2) / 4 := by linarith
  have h₁ : i.vector.val 1 = ((i.val 0 : ℝ) + 2 * i.val 1 + i.val 2) / 2 := by linarith
  have h₂ : i.vector.val 2 = ((i.val 0 : ℝ) + 2*i.val 1 + 3*i.val 2) / 4 := by linarith
  rw [h₀, h₁, h₂]
  unfold exponent
  push_cast
  ring

theorem twist_pow (i : Label) : i.twist = q ^ exponent i := by
  rw [Weight.twist, casimir, typeA, DynkinType.dualCoxeter_A, q, ← Complex.exp_nat_mul]
  push_cast
  ring_nf


theorem twist_ne (a : Label) : a.twist ≠ 0 := by rw [twist_pow]; exact pow_ne_zero _ q_ne

theorem twist_eq_one_iff (a : Label) :
    a.twist = 1 ↔ a = empty ∨ a = boson ∨ a = adjointWeight ∨ a = adjointComplement := by
  rw [twist_pow,q_prim.pow_eq_one_iff_dvd]
  exact (show ∀ a : Label, 64 ∣ exponent a ↔
    a = empty ∨ a = boson ∨ a = adjointWeight ∨ a = adjointComplement by decide +kernel) a

end CatLib.WZW.SpecialLinearFour
