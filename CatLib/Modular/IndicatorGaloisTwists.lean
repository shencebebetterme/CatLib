/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:28:15 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic

/-! # The generalized-indicator argument for Galois covariance of twists

Dong–Lin–Ng, Lemma 5.3, reads the Galois permutation of a simple label
from indicator rotation. Comparing the two positive lengths 1 and a+1
then singles out the a²-th power of that label's twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularIndicators
open scoped BigOperators

variable {L : Type*} [Fintype L] {S : L → L → ℂ} {θ : L → ℂ}
  {σ : ℂ ≃+* ℂ} {π : Equiv.Perm L} {ε : L → ℂ} {a : ℕ}
  (columns : ∀ i j, σ (S j i) = ε i * S j (π i))
  (powers : ∀ i, σ (θ i) = θ i ^ a)

include columns powers

/-- The coordinate form of Dong–Lin–Ng Lemma 5.3. A quarter turn exchanges
(a,l) with (l,-a). The finite-order trace at (l,-1) transforms into the
trace at (l,-a), while at (1,l) it is an integer multiplicity times a twist. -/
theorem galois_indicator_rotation {l : ℕ} (I : ℕ → ℤ → L → ℂ) (n : L → ℕ)
    (base : ∀ i, I 1 l i = (n i : ℂ) * (θ i)⁻¹ ^ l)
    (turnOne : ∀ i, I 1 l i = ∑ j, S j i * I l (-1) j)
    (turn : ∀ i, I a l i = ∑ j, S j i * I l (-(a : ℤ)) j)
    (powerTrace : ∀ j, σ (I l (-1) j) = I l (-(a : ℤ)) j) (i : L) :
    ε i * I a l (π i) = (n i : ℂ) * (θ i)⁻¹ ^ (a*l) := by
  calc
    _ = σ (I 1 l i) := by
      rw [turn,turnOne,map_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [map_mul,columns,powerTrace,mul_assoc])
    _ = _ := by
      rw [base,map_mul,map_natCast,map_pow,map_inv₀,powers,pow_mul]
      simp only [inv_pow]

/-- Two positive lengths suffice for the squared-exponent rule. A full
rotation multiplies an indicator by the inverse twist. Comparing lengths
1 and a+1 at a label with nonzero (1,0)-multiplicity cancels this indicator.
These lengths are both coprime to a. -/
theorem twist_square_of_rotated_indicators (i : L) (I : ℕ → ℤ → L → ℂ) (n : L → ℕ)
    (positive : n i ≠ 0) (nz : θ i ≠ 0)
    (base : ∀ (l : ℕ) j, I 1 l j = (n j : ℂ) * (θ j)⁻¹ ^ l)
    (turn : ∀ (m l : ℕ) j, I m l j = ∑ k, S k j * I l (-(m : ℤ)) k)
    (powerTrace : ∀ l : ℕ, a.Coprime l → ∀ j, σ (I l (-1) j) = I l (-(a : ℤ)) j)
    (fullTurn : I a ((a+1:ℕ):ℤ) (π i) = (θ (π i))⁻¹ * I a 1 (π i)) :
    θ (π i) = θ i ^ (a^2) := by
  have h (l : ℕ) (hl : a.Coprime l) :
      ε i * I a l (π i) = (n i : ℂ) * (θ i)⁻¹^(a*l) :=
    galois_indicator_rotation columns powers I n (base l) (turn 1 l) (turn a l) (powerTrace l hl) i
  have first := h 1 (Nat.coprime_one_right a)
  have last := h (a+1) (by simp)
  simp only [Nat.cast_one,mul_one] at first
  rw [fullTurn,mul_left_comm,first] at last
  have scalar : (n i : ℂ) * (θ i)⁻¹^a ≠ 0 := mul_ne_zero (by exact_mod_cast positive)
    (pow_ne_zero _ (inv_ne_zero nz))
  have same : (θ (π i))⁻¹ = (θ i)⁻¹^(a^2) := by
    apply mul_right_cancel₀ scalar
    rw [last,show a*(a+1)=a^2+a by ring,pow_add]
    ring
  apply inv_injective
  simpa only [inv_pow] using same

end CatLib.ModularIndicators
