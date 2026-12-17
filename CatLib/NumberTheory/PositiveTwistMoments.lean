/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:41:00 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Positivity of Fourier moments of a finite twist measure

Testing the measure against the squared norm of a Laurent polynomial gives
a positive Toeplitz form and bounds any prescribed atom from its moments.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistMoments
open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A Fourier coefficient at any integer frequency, allowing repeated atoms. -/
def fourierMoment (w : I → ℝ) (z : I → ℂ) (k : ℤ) : ℂ :=
  ∑ i, (w i : ℂ) * z i ^ k

/-- Integrating a squared Laurent polynomial computes the quadratic form in
the Toeplitz matrix of the Fourier moments. -/
theorem integral_normSq (w : I → ℝ) (z : I → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (c : J → ℂ) (k : J → ℤ) :
    ((∑ i, w i * ‖∑ a, c a * z i ^ k a‖^2 : ℝ) : ℂ) =
      ∑ a, ∑ b, c a * conj (c b) * fourierMoment w z (k a - k b) := by
  have nz i : z i ≠ 0 := fun h => by simpa [h] using unit i
  have dual i a b : z i ^ k a * conj (z i ^ k b) = z i ^ (k a - k b) := by
    rw [map_zpow₀,←Complex.inv_eq_conj (unit i),inv_zpow,zpow_sub₀ (nz i),div_eq_mul_inv]
  calc
    _ = ∑ i, ∑ a, ∑ b, c a * conj (c b) * ((w i : ℂ) * z i ^ (k a - k b)) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm (conj _) _]
      simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [←dual]
      ring
    _ = _ := by
      simp only [fourierMoment,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Every finite Toeplitz quadratic form of a positive atomic measure is
nonnegative. Both its dimension and its integer frequencies are arbitrary. -/
theorem toeplitz_nonneg (w : I → ℝ) (z : I → ℂ) (positive : ∀ i, 0 ≤ w i)
    (unit : ∀ i, ‖z i‖ = 1) (c : J → ℂ) (k : J → ℤ) :
    0 ≤ (∑ a, ∑ b, c a * conj (c b) * fourierMoment w z (k a - k b)).re := by
  rw [← integral_normSq w z unit,Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (positive i) (sq_nonneg _)

/-- An arbitrary polynomial test bounds the mass of the atoms at a chosen
phase from the known Fourier coefficients. -/
theorem fourier_atom_bound (w : I → ℝ) (z : I → ℂ) (positive : ∀ i, 0 ≤ w i)
    (unit : ∀ i, ‖z i‖ = 1) (c : J → ℂ) (k : J → ℤ) (s : Finset I)
    (v : ℂ) (atom : ∀ i ∈ s, z i = v) :
    (∑ i ∈ s, w i) * ‖∑ a, c a * v ^ k a‖^2 ≤
      (∑ a, ∑ b, c a * conj (c b) * fourierMoment w z (k a - k b)).re := by
  rw [← integral_normSq w z unit,Complex.ofReal_re,Finset.sum_mul]
  calc
    _ = ∑ i ∈ s, w i * ‖∑ a, c a * z i ^ k a‖^2 := by
      exact Finset.sum_congr rfl fun i hi => by rw [atom i hi]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (positive i) (sq_nonneg _))

end CatLib.TwistMoments
