/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:42:23 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Boundary entries of the level-`k` recoupling matrices

When the right channel is the vacuum, the exchange of the other two edges
contributes the sign `(-1)^((a+b-x)/2)`. The absolute value is the square
root of the ratio of quantum dimensions `d(x) / (d(a) * d(b))`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
namespace Racah

variable {k : ℕ}

private theorem alternating_cap (a b x : Weight k) (h : (channels k).allows a b x) :
    let p := (a.val+b.val+x.val)/2
    alternating k p p b a (a.val+b.val) p p = (-1 : ℝ)^p * (deltaSq k a b x)⁻¹ := by
  rw [allows_iff, fusion_eq_one_iff] at h
  obtain ⟨_, ⟨s, hs⟩, _, _, _⟩ := h
  dsimp only [alternating, deltaSq]
  set p := (a.val+b.val+x.val)/2
  rw [show max (max p p) (max b.val a.val) = p by omega,
    show min k (min (a.val+b.val) (min p p)) = p by omega,
    Finset.Icc_self, Finset.sum_singleton, show a.val+b.val-p = p-x.val by omega]
  simp only [Nat.sub_self, qFactorial_zero, one_mul, mul_one, inv_div]
  ring

theorem entry_cap (a b x : Weight k) (h : (channels k).allows a b x) :
    entry k a b b a x 0 =
      (-1 : ℝ)^((a.val+b.val-x.val)/2) * Real.sqrt (qdim k x / (qdim k a * qdim k b)) := by
  have hd := deltaSq_pos a b x h
  have hx := qdim_pos k x
  have ha := qdim_pos k a
  have hb := qdim_pos k b
  have low : qNumber k (0+1) = 1 := (qNumber_succ k (0 : Weight k)).trans (qdim_zero k)
  have da : deltaSq k a 0 a = (qdim k a)⁻¹ := by
    rw [deltaSq_swap, deltaSq_reflect, deltaSq_vacuum]
  have rad : qdim k x * deltaSq k a b x * deltaSq k a b x * (qdim k b)⁻¹ * (qdim k a)⁻¹ =
      (deltaSq k a b x)^2 * (qdim k x / (qdim k a * qdim k b)) := by field_simp
  unfold entry
  rw [show (a.val+b.val+b.val+a.val)/2 = a.val+b.val by omega,
    show (x.val+b.val+a.val)/2 = (a.val+b.val+x.val)/2 by omega,
    show (b.val+b.val+0)/2 = b.val by omega, show (a.val+0+a.val)/2 = a.val by omega,
    show (a.val+x.val+b.val+0)/2 = (a.val+b.val+x.val)/2 by omega,
    show (b.val+x.val+a.val+0)/2 = (a.val+b.val+x.val)/2 by omega,
    alternating_cap a b x h, deltaSq_reflect k x b a, deltaSq_vacuum, da,
    qNumber_succ, low, mul_one, rad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  rw [allows_iff, fusion_eq_one_iff] at h
  obtain ⟨_, ⟨s, hs⟩, _, _, _⟩ := h
  have sign : (-1 : ℝ)^(a.val+b.val) * (-1 : ℝ)^((a.val+b.val+x.val)/2) =
      (-1 : ℝ)^((a.val+b.val-x.val)/2) := by
    rw [← pow_add, show a.val+b.val+(a.val+b.val+x.val)/2 =
      (a.val+b.val-x.val)/2 + 2*s by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [mul_mul_mul_comm, sign, mul_right_comm (deltaSq k a b x), mul_inv_cancel₀ hd.ne', one_mul]

private theorem alternating_right (a b d : Weight k) (h : (channels k).allows a b d) :
    let p := (a.val+b.val+d.val)/2
    alternating k p d b p p p (b.val+d.val) = (-1 : ℝ)^p * (deltaSq k a b d)⁻¹ := by
  rw [allows_iff, fusion_eq_one_iff] at h
  obtain ⟨_, ⟨s, hs⟩, _, _, _⟩ := h
  dsimp only [alternating, deltaSq]
  set p := (a.val+b.val+d.val)/2
  rw [show max (max p d.val) (max b.val p) = p by omega,
    show min k (min p (min p (b.val+d.val))) = p by omega,
    Finset.Icc_self, Finset.sum_singleton, show b.val+d.val-p = p-a.val by omega]
  simp only [Nat.sub_self, qFactorial_zero, one_mul, mul_one, inv_div]
  ring

theorem entry_right (a b d : Weight k) (h : (channels k).allows a b d) :
    entry k a b 0 d d b = 1 := by
  have hd := deltaSq_pos a b d h
  have hb := qdim_pos k b
  have hd' := qdim_pos k d
  have da (x : Weight k) : deltaSq k x 0 x = (qdim k x)⁻¹ := by
    rw [deltaSq_swap, deltaSq_reflect, deltaSq_vacuum]
  have rad : qdim k d * qdim k b * deltaSq k a b d * (qdim k d)⁻¹ *
      (qdim k b)⁻¹ * deltaSq k a b d = (deltaSq k a b d)^2 := by field_simp
  unfold entry
  rw [show (a.val+b.val+0+d.val)/2 = (a.val+b.val+d.val)/2 by omega,
    show (d.val+0+d.val)/2 = d.val by omega, show (b.val+0+b.val)/2 = b.val by omega,
    show (a.val+d.val+0+b.val)/2 = (a.val+b.val+d.val)/2 by omega,
    show (b.val+d.val+d.val+b.val)/2 = b.val+d.val by omega,
    alternating_right a b d h, da, da, qNumber_succ, qNumber_succ, rad, Real.sqrt_sq hd.le]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hd.ne', mul_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

end Racah

/-- Contracting the right pair to the tensor unit leaves the signed dimension ratio. -/
theorem racahF_cap (k : ℕ) (a b x : Weight k) (h : (channels k).allows a b x) :
    racahF k a b b a x 0 = (-1 : ℂ)^((a.val+b.val-x.val)/2) *
      (Real.sqrt (qdim k x / (qdim k a * qdim k b)) : ℂ) := by
  have hx : (channels k).allows x b a := by
    rw [allows_iff, fusion_eq_one_iff] at h ⊢
    obtain ⟨_, ⟨s, _⟩, _, _, _⟩ := h
    exact ⟨by omega, ⟨s, by omega⟩, by omega, by omega, by omega⟩
  have ha : (channels k).allows a 0 a := by simp [allows_iff]
  simp [racahF, h, hx, ha, Racah.entry_cap a b x h]

/-- Rebracketing across a final vacuum has coefficient `F(a,b,0;d)[d,b] = 1`. -/
theorem racahF_right (k : ℕ) (a b d : Weight k) (h : (channels k).allows a b d) :
    racahF k a b 0 d d b = 1 := by
  have ha (x : Weight k) : (channels k).allows x 0 x := by simp [allows_iff]
  simp [racahF, h, ha, Racah.entry_right a b d h]

end CatLib.SlTwo
