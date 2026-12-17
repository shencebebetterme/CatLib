/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:18:47 +08:00
-/
module

public import CatLib.Models.SlTwo.Table
public import CatLib.FusionCategory.FusionChannels

/-! # Exchange phases for the affine sl₂ fusion channels

Weights here are twice the spin. On an allowed channel `a ⊗ b → c` the
exchange is `(-1)^((a+b-c)/2) u(c) / (u(a) u(b))`, where `u(j)^2 = θ(j)`.
The choice of square root is fixed by the Casimir exponent, including for
odd weights. See [arXiv:1210.5605, Appendix A.3](https://arxiv.org/abs/1210.5605).
-/

@[expose] public section
noncomputable section
open scoped Matrix
namespace CatLib.SlTwo

/-- The channels of the truncated Clebsch–Gordan product, with vacuum `0`. -/
def channels (k : ℕ) : FusionChannels (Weight k) where
  unit := 0
  allows a b c := decide (fusion k a b c = 1)
  unit_left a b := by by_cases h : a = b <;> simp [fusion_zero_left, h]
  unit_right a b := by by_cases h : a = b <;> simp [fusion_zero_right, h]

theorem allows_iff (k : ℕ) (a b c : Weight k) :
    (channels k).allows a b c ↔ fusion k a b c = 1 := decide_eq_true_iff

theorem channels_symmetric (k : ℕ) (a b c : Weight k) :
    (channels k).allows a b c = (channels k).allows b a c := by
  simp only [channels, fusion_comm k a b]

@[simp] theorem allows_vacuum (k : ℕ) (a b : Weight k) :
    (channels k).allows a b 0 ↔ a = b := by
  rw [allows_iff, fusion_zero_out]
  by_cases h : a = b <;> simp [h, Ne.symm]

/-- The Casimir half twist `u(j) = exp(π i j(j+2) / (4(k+2)))`. -/
def halfTwist (k : ℕ) (j : Weight k) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) * ((j.val : ℂ) + 2)) / (4 * ((k : ℂ) + 2)))

@[simp] theorem halfTwist_zero (k : ℕ) : halfTwist k 0 = 1 := by simp [halfTwist]

theorem halfTwist_ne_zero (k : ℕ) (a : Weight k) : halfTwist k a ≠ 0 := Complex.exp_ne_zero _

theorem halfTwist_sq (k : ℕ) (a : Weight k) : halfTwist k a ^ 2 = twist k a := by
  rw [halfTwist, sq, ← Complex.exp_add, twist_def]
  congr 1
  have hk : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  field_simp
  ring

@[simp] theorem norm_halfTwist (k : ℕ) (a : Weight k) : ‖halfTwist k a‖ = 1 := by
  have h := norm_twist k a
  rw [← halfTwist_sq, norm_pow] at h
  nlinarith [norm_nonneg (halfTwist k a)]

/-- The exchange coefficient `Rᶜₐᵦ` in the symmetric gauge, extended by zero off the channels. -/
def crossing (k : ℕ) (a b c : Weight k) : ℂ :=
  if (channels k).allows a b c then
    (-1 : ℂ) ^ ((a.val + b.val - c.val) / 2) * halfTwist k c / (halfTwist k a * halfTwist k b)
  else 0

theorem crossing_comm (k : ℕ) (a b c : Weight k) : crossing k a b c = crossing k b a c := by
  rw [crossing, crossing, channels_symmetric k a b, Nat.add_comm a.val,
    mul_comm (halfTwist k a)]

theorem crossing_zero (k : ℕ) (a b c : Weight k) (h : ¬ (channels k).allows a b c) :
    crossing k a b c = 0 := ite_eq_right h

theorem norm_crossing (k : ℕ) (a b c : Weight k) (h : (channels k).allows a b c) :
    ‖crossing k a b c‖ = 1 := by
  simp [crossing, h, norm_pow]

theorem crossing_ne_zero (k : ℕ) (a b c : Weight k) (h : (channels k).allows a b c) :
    crossing k a b c ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_crossing k a b c h]; exact one_ne_zero)

/-- The exchange of a weight with the vacuum is trivial. -/
@[simp] theorem crossing_zero_left (k : ℕ) (a : Weight k) : crossing k 0 a a = 1 := by
  simp [crossing, allows_iff, halfTwist_ne_zero]

/-- The vacuum exchange detects the Frobenius–Schur sign `(-1)^a`. -/
theorem twist_mul_crossing_vacuum (k : ℕ) (a : Weight k) :
    twist k a * crossing k a a 0 = (-1 : ℂ) ^ a.val := by
  have h : (a.val + a.val) / 2 = a.val := by omega
  rw [crossing, ite_eq_left ((allows_vacuum k a a).mpr rfl), ← halfTwist_sq]
  simp only [Fin.val_zero, Nat.sub_zero, h, halfTwist_zero, mul_one]
  field_simp [halfTwist_ne_zero]

/-- On each channel the double crossing is `θ(c) / (θ(a) θ(b))`. -/
theorem crossing_balancing (k : ℕ) (a b c : Weight k) (h : (channels k).allows a b c) :
    twist k c = twist k a * twist k b * crossing k a b c * crossing k b a c := by
  rw [crossing_comm k b a, mul_assoc, ← sq, crossing, ite_eq_left h, div_pow, mul_pow,
    pow_right_comm (-1 : ℂ) _ 2, neg_one_sq, one_pow, one_mul, mul_pow,
    halfTwist_sq, halfTwist_sq, halfTwist_sq, mul_div_cancel₀]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The normalized sine matrix is the sum of exchange products weighted by `d(c)`. -/
theorem sMatrix_eq_crossing_sum (k : ℕ) (a b : Weight k) :
    (sMatrix k a b : ℂ) = ∑ c, crossing k a b c * crossing k b a c * (qdim k c : ℂ) := by
  rw [balancing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : (channels k).allows a b c
  · rw [(allows_iff k a b c).mp h, Nat.cast_one, one_mul, crossing_balancing k a b c h]
    have ha : twist k a ≠ 0 := Complex.exp_ne_zero _
    have hb : twist k b ≠ 0 := Complex.exp_ne_zero _
    field_simp
  · have hz : fusion k a b c = 0 := (fusion_eq_ite k a b c).trans
      (ite_eq_right (mt (allows_iff k a b c).mpr h))
    simp [hz, crossing_zero k a b c h]

/-- The complex form of the S-matrix with vacuum entry `1`. -/
def complexS (k : ℕ) : Matrix (Weight k) (Weight k) ℂ := fun a b ↦ sMatrix k a b

/-- Orthogonality over `ℂ` implies `det S ≠ 0` at every level, including level zero. -/
theorem complexS_det_ne_zero (k : ℕ) : (complexS k).det ≠ 0 := by
  let D : ℂ := ((∑ a : Weight k, qdim k a ^ 2 : ℝ) : ℂ)
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Finset.sum_pos (fun a _ ↦ sq_pos_of_pos (qdim_pos k a)) ⟨0, Finset.mem_univ _⟩).ne'
  have h : complexS k * (complexS k)ᴴ = Matrix.diagonal (fun _ ↦ D) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.conjTranspose_apply, complexS, sMatrix_orthog, D]
  have hd : (complexS k * (complexS k)ᴴ).det ≠ 0 := by
    rw [h, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hD
  rw [Matrix.det_mul] at hd
  exact left_ne_zero_of_mul hd

end CatLib.SlTwo
