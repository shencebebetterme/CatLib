/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.Ising.Symbols
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Dimensions, ribbon twists and the Ising S-matrix

In the order `𝟙, ψ, σ`, the simple dimensions are `1, 1, √2` and the twists
are `1, -1, exp(πi/8)`. The two channels of `σ ⊗ σ` have opposite monodromy
phases, which explains the vanishing spin-spin entry of S.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising

/-- The spin dimension is twice the normalized Hadamard coefficient. -/
def dimension (a : Label) : ℂ := if a = 2 then 2 * hadamard else 1

theorem dimension_mul_F (a : Label) : dimension a * associator a a a a 0 0 = 1 := by
  rw [vacuumEntry]
  by_cases h : a = 2 <;> simp [dimension, h]
  linear_combination 2 * hadamard_sq

def twistExponent (a : Label) : ℕ := if a = 2 then 1 else if a = 1 then 8 else 0

/-- Twist eigenvalues on the three simple labels. -/
def twist (a : Label) : ℂˣ := (Units.mk0 ζ (Complex.exp_ne_zero _)) ^ twistExponent a

@[simp] theorem twist_unit : (twist 0 : ℂ) = 1 := by
  change ζ ^ 0 = 1
  exact pow_zero ζ

@[simp] theorem twist_fermion : (twist 1 : ℂ) = -1 := ζ_pow_eight

@[simp] theorem twist_spin : (twist 2 : ℂ) = ζ := by
  change ζ ^ 1 = ζ
  exact pow_one ζ

theorem balancing (a b c : Label) (h : fusion a b c) :
    (twist c : ℂ) = (twist a : ℂ) * (twist b : ℂ) * braiding a b c * braiding b a c := by
  have h' : fusion b a c := (show ∀ a b c : Label, fusion a b c → fusion b a c by decide) a b c h
  have he : ∀ a b c : Label, fusion a b c →
      twistExponent c = (twistExponent a + twistExponent b +
        exchangeExponent a b c + exchangeExponent b a c) % 16 := by decide
  change ζ ^ twistExponent c = ζ ^ twistExponent a * ζ ^ twistExponent b *
    braiding a b c * braiding b a c
  simp only [braiding, rSymbol, h, h', ite_true, value, pow_zero, one_mul, ← pow_add]
  exact (congrArg (ζ ^ ·) (he a b c h)).trans (phase_mod _)

/-- Twisting and then crossing two copies of a self-dual line cancels on its vacuum channel. -/
theorem twist_vacuum_exchange (a : Label) : (twist a : ℂ) * braiding a a 0 = 1 := by
  change ζ ^ twistExponent a * braiding a a 0 = 1
  fin_cases a <;> norm_num [twistExponent, braiding, rSymbol, fusion, exchangeExponent, value,
    ζ_pow_eight]
  simpa only [pow_succ, mul_comm] using ζ_pow_sixteen

/-- The trigonometric choice of phase fixes the positive square root in the spin dimension. -/
theorem dimension_spin : dimension 2 = (Real.sqrt 2 : ℂ) := by
  have h₂ : ζ ^ 2 = Complex.exp ((↑(Real.pi / 4) : ℂ) * Complex.I) := by
    rw [ζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h₄ : ζ ^ 4 = Complex.I := by
    rw [ζ, ← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at h₂
  simp only [dimension, ite_true, hadamard, show ζ ^ 6 = ζ ^ 2 * ζ ^ 4 by ring, h₂, h₄]
  push_cast
  linear_combination (-(↑(Real.sqrt 2) : ℂ) / 2) * Complex.I_sq

/-- The unnormalized S-matrix of Ising in the order unit, fermion, spin. -/
def S : Matrix Label Label ℂ :=
  !![1, 1, dimension 2; 1, 1, -dimension 2; dimension 2, -dimension 2, 0]

private theorem mixed_monodromy : ζ ^ 12 * ζ ^ 12 = -1 := by
  rw [← pow_add, show 12 + 12 = 8 * 3 from rfl, pow_mul, ζ_pow_eight]
  norm_num

private theorem even_monodromy : ζ ^ 15 * ζ ^ 15 = -(ζ ^ 3 * ζ ^ 3) := by
  rw [← pow_add, ← pow_add, show 15 + 15 = 8 * 3 + (3 + 3) from rfl, pow_add,
    pow_mul, ζ_pow_eight]
  ring

/-- Taking the trace on each simple fusion channel gives the entries of S. -/
theorem S_eq_braiding_sum (a b : Label) :
    S a b = ∑ c, braiding a b c * braiding b a c * dimension c := by
  fin_cases a <;> fin_cases b <;>
    norm_num [S, Fin.sum_univ_succ, braiding, rSymbol, value, fusion, exchangeExponent,
      dimension, ζ_pow_eight, mixed_monodromy, even_monodromy]

/-- The unnormalized S-matrix has square four times the identity. -/
theorem S_squared : S * S = (4 : ℂ) • (1 : Matrix Label Label ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [S, Matrix.mul_apply, Fin.sum_univ_succ, dimension, Matrix.one_apply] <;>
    ring_nf <;> norm_num [hadamard_sq]

/-- Nondegeneracy of the Ising S-matrix. -/
theorem S_det_ne_zero : S.det ≠ 0 := by
  intro h
  have hdet := congrArg Matrix.det S_squared
  norm_num [Matrix.det_mul, Matrix.det_smul, h] at hdet

end CatLib.Ising
