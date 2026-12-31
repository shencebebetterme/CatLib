/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:59:49 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ShiftExpansion

/-! # Slopes of generalized geometric progressions
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {x y : ℂ} {u v : Samples} {P Q : ℂ[X]}


def polynomial (P : ℂ[X]) : Samples := fun j => P.eval (j:ℂ)

theorem poly_slope (P : ℂ[X]) : Slope κ (polynomial P) (polynomial (derivative P)) := by
  induction P using Polynomial.induction_on with
  | C a =>
    unfold polynomial
    simpa only [Pi.zero_def,derivative_C,eval_zero,eval_C] using (Slope.constant (κ := κ) a)
  | add p q h k =>
    unfold polynomial
    simpa only [polynomial,derivative_add,eval_add,Pi.add_def] using h.add k
  | monomial n a h =>
    unfold polynomial
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one]
    simpa only [times,polynomial,eval_add,eval_mul,eval_X,eval_C,mul_one,Pi.add_def,Pi.mul_def,
      Pi.one_def] using h.mul Slope.time

def next (κ : ℂ ≃+* PadicAlgCl ℓ) (x : ℂ) (P : ℂ[X]) :=
  derivative P + C (coord κ x) * P

theorem next_ne (h : Near κ x) (p : 0 < priority κ x) (k : P ≠ 0) :
    next κ x P ≠ 0 := by
  have q : coord κ x ≠ 0 := by
    rw [← coord_one (κ := κ),ne_eq,h.unique near_one]
    exact expand p
  intro e
  have eq := congrArg (fun p : ℂ[X] => p.coeff P.natDegree) e
  dsimp only [next] at eq
  rw [coeff_add,coeff_derivative,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    zero_mul,zero_add,coeff_C_mul,coeff_natDegree,coeff_zero] at eq
  exact (mul_ne_zero q (leadingCoeff_ne_zero.mpr k)) eq

theorem wave_slope (h : Near κ x) (P : ℂ[X]) :
    Slope κ (wave x P) (wave x (next κ x P)) := by
  have s := (poly_slope P).mul (Slope.geometric h)
  have e : polynomial (derivative P) * monomial x + polynomial P *
      (coord κ x • monomial x) = wave x (next κ x P) := by
    ext1 j
    simp only [polynomial,monomial,wave,next,eval_add,eval_mul,eval_C,Pi.add_apply,Pi.mul_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  rwa [e] at s

end CatLib.Frobenius.Growth.Torus
