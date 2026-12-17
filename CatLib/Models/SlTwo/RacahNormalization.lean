/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:26:42 +08:00
-/
module

public import CatLib.Models.SlTwo.Racah
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Unit and vacuum entries of the quantum Racah matrix

If a trivalent vertex carries the vacuum, the Racah sum has one term.
Its sign cancels the outer sign in the triangle and leaves the sign
`(-1)^a` when both intermediate channels are the vacuum.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
namespace Racah

variable {k : ℕ}

/-- The triangle with a zero edge has `Δ(a,a,0)² = 1 / [a+1]`. -/
theorem deltaSq_vacuum (a : Weight k) : deltaSq k a a 0 = (qdim k a)⁻¹ := by
  have ha := (qFactorial_pos k a (by omega)).ne'
  unfold deltaSq
  simp only [show (a.val + a.val + 0) / 2 = a.val by omega, Nat.sub_self, Nat.sub_zero,
    qFactorial_zero, one_mul, qFactorial_succ]
  rw [← one_div, div_eq_div_iff (mul_ne_zero ha (qdim_pos k a).ne') (qdim_pos k a).ne']
  ring

theorem deltaSq_pos (a b d : Weight k) (h : (channels k).allows a b d) :
    0 < deltaSq k a b d := by
  rw [allows_iff, fusion_eq_one_iff] at h
  unfold deltaSq
  dsimp
  apply div_pos
  · exact mul_pos (mul_pos (qFactorial_pos _ _ (by omega)) (qFactorial_pos _ _ (by omega)))
      (qFactorial_pos _ _ (by omega))
  · exact qFactorial_pos _ _ (by omega)

private theorem alternating_triangle (a b d : Weight k) (h : (channels k).allows a b d) :
    let p := (a.val+b.val+d.val)/2
    alternating k a p b p p (a.val+b.val) p = (-1 : ℝ)^p * (deltaSq k a b d)⁻¹ := by
  rw [allows_iff, fusion_eq_one_iff] at h
  obtain ⟨_, ⟨s, hs⟩, _, _, _⟩ := h
  dsimp only [alternating, deltaSq]
  set p := (a.val+b.val+d.val)/2
  rw [show max (max a.val p) (max b.val p) = p by omega,
    show min k (min p (min (a.val+b.val) p)) = p by omega,
    Finset.Icc_self, Finset.sum_singleton, show a.val+b.val-p = p-d.val by omega]
  simp only [Nat.sub_self, qFactorial_zero, mul_one, inv_div]
  ring

/-- The unit triangle has coefficient `F(a,0,b;d)[a,b] = 1`. -/
theorem entry_triangle (a b d : Weight k) (h : (channels k).allows a b d) :
    entry k a 0 b d a b = 1 := by
  have ha := qdim_pos k a
  have hb := qdim_pos k b
  have hd := deltaSq_pos a b d h
  have rad : qdim k a * qdim k b * (qdim k a)⁻¹ * deltaSq k a b d *
      (qdim k b)⁻¹ * deltaSq k a b d = (deltaSq k a b d) ^ 2 := by
    field_simp
  have da : deltaSq k a 0 a = (qdim k a)⁻¹ := by
    rw [deltaSq_swap, deltaSq_reflect, deltaSq_vacuum]
  have db : deltaSq k 0 b b = (qdim k b)⁻¹ := by
    rw [deltaSq_reflect, deltaSq_vacuum]
  unfold entry
  rw [qNumber_succ, qNumber_succ, da, db, rad, Real.sqrt_sq hd.le,
    show (a.val+0+a.val)/2 = a.val by omega,
    show (0+b.val+b.val)/2 = b.val by omega,
    show (a.val+a.val+b.val+b.val)/2 = a.val+b.val by omega,
    show (0+a.val+d.val+b.val)/2 = (a.val+b.val+d.val)/2 by omega,
    Nat.add_zero, alternating_triangle a b d h]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hd.ne', mul_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem alternating_vacuum (a : Weight k) :
    alternating k a a a a (a.val+a.val) a a = (-1 : ℝ)^a.val * qdim k a := by
  unfold alternating
  rw [show max (max a.val a.val) (max a.val a.val) = a.val by omega,
    show min k (min (a.val+a.val) (min a.val a.val)) = a.val by omega,
    Finset.Icc_self, Finset.sum_singleton, qFactorial_succ]
  simp only [Nat.sub_self, qFactorial_zero, Nat.add_sub_cancel, mul_one, one_mul]
  have ha := qFactorial_pos k a (by omega)
  field_simp

/-- The indicator is the signed vacuum entry `d(a) * F(a,a,a;a)[0,0] = (-1)^a`. -/
theorem entry_vacuum (a : Weight k) :
    qdim k a * entry k a a a a 0 0 = (-1 : ℝ)^a.val := by
  have ha := qdim_pos k a
  have da : deltaSq k 0 a a = (qdim k a)⁻¹ := by
    rw [deltaSq_reflect, deltaSq_vacuum]
  have db : deltaSq k a 0 a = (qdim k a)⁻¹ := by rw [deltaSq_swap, da]
  have low : qNumber k (0+1) = 1 := (qNumber_succ k (0 : Weight k)).trans (qdim_zero k)
  have rad (x : ℝ) : x * x * x * x = (x^2)^2 := by ring
  unfold entry
  rw [show (a.val+a.val+a.val+a.val)/2 = a.val+a.val by omega,
    show (a.val+a.val+0)/2 = a.val by omega, show (0+a.val+a.val)/2 = a.val by omega,
    show (a.val+0+a.val)/2 = a.val by omega, show (a.val+0+a.val+0)/2 = a.val by omega,
    alternating_vacuum, low, one_mul, one_mul, deltaSq_vacuum, da, db, rad,
    Real.sqrt_sq (sq_nonneg _), pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  field_simp

end Racah

theorem racahF_triangle (k : ℕ) (a b d : Weight k) (h : (channels k).allows a b d) :
    racahF k a 0 b d a b = 1 := by
  have ha : (channels k).allows a 0 a := by simp [allows_iff]
  have hb : (channels k).allows 0 b b := by simp [allows_iff]
  simp [racahF, ha, hb, h, Racah.entry_triangle a b d h]

theorem racahF_vacuum (k : ℕ) (a : Weight k) :
    (qdim k a : ℂ) * racahF k a a a a 0 0 = (-1 : ℂ)^a.val := by
  have ha : (channels k).allows a 0 a := by simp [allows_iff]
  have hb : (channels k).allows 0 a a := by simp [allows_iff]
  simpa [racahF, ha, hb] using congrArg Complex.ofReal (Racah.entry_vacuum a)

end CatLib.SlTwo
