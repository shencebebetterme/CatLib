/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:12:45 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Midpoint
public import CatLib.NumberTheory.SmallHouse.Harmonics

/-! # Three rotations of a complex coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
open Harmonic
variable {u z c : ℂ}

/-- A vertex of a regular triangle projects to at least half its radius. -/
theorem triangle_peak (hu : IsPrimitiveRoot u 3) (nz : z ≠ 0) :
    ∃ k < 3, ‖z‖ ≤ 2*(u^k*z).re := by
  let v := z / (‖z‖:ℂ)
  have pos := norm_pos_iff.mpr nz
  have unit : ‖v‖ = 1 := by simp [v,pos.ne']
  have one := tone_sum hu.pow_eq_one v
  rw [ite_eq_right (hu.ne_one (by decide))] at one
  have two := tone_second hu (by decide) unit
  by_contra! bad
  have lt (k : ℕ) (hk : k ∈ range 3) : tone u v k < 1 := by
    rw [tone,show u^k*v = (u^k*z) / (‖z‖:ℂ) by unfold v; rw [mul_div_assoc],
      Complex.div_ofReal_re,← mul_div_assoc,div_lt_iff₀ pos,one_mul]
    exact bad k (mem_range.mp hk)
  have lb (k : ℕ) : -2 ≤ tone u v k := by
    have b := (abs_le.mp ((Complex.abs_re_le_norm (u^k*v)).trans_eq
      (by simp [unit,Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by decide)] :
        ‖u^k*v‖ = 1))).1
    unfold tone
    linarith
  obtain ⟨j,hj,ge⟩ := exists_le_of_sum_le (show (range 3).Nonempty from ⟨0,by decide⟩)
    (f := fun _ => (0:ℝ)) (g := tone u v) (by rw [sum_const_zero,one])
  have h := sum_lt_sum (s := range 3) (f := fun k => tone u v k ^2 + tone u v k)
    (g := fun _ => (2:ℝ)) (fun k hk => by
      nlinarith [mul_nonneg (by linarith [lb k] : 0 ≤ tone u v k + 2)
        (sub_nonneg.mpr (lt k hk).le)]) ⟨j,hj,by nlinarith [lt j hj]⟩
  rw [sum_add_distrib,one,two,sum_const,card_range,nsmul_eq_mul] at h
  norm_num at h

theorem triangle_centered (hu : IsPrimitiveRoot u 3) (nz : z ≠ 0)
    (bound : ∀ k : ℕ, ‖u^k*z + conj (u^k*z)‖ ≤ 76/33) :
    ‖z‖^2 < 2 := by
  obtain ⟨k,_,h⟩ := triangle_peak (hu.pow_of_coprime 2 (by decide)) (pow_ne_zero 2 nz)
  rw [norm_pow,pow_right_comm,← mul_pow] at h
  let w := u^k*z
  have sq : ‖w + conj w‖^2 = 2*‖z‖^2 + 2*(w^2).re := by
    have e : ‖w‖ = ‖z‖ := by simp [w,Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by decide)]
    rw [← e]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im,show w^2 = w*w from pow_two _,Complex.mul_re]
    ring
  have b : ‖w + conj w‖^2 ≤ (76/33)^2 := pow_le_pow_left₀ (norm_nonneg _) (bound k) _
  rw [sq] at b
  change ‖z‖^2 ≤ 2*(w^2).re at h
  linarith

theorem triangle_shifted (hu : IsPrimitiveRoot u 3) (nz : z ≠ 0) (r : conj c = c)
    (bound : ∀ k : ℕ, ‖c + (u^k*z + conj (u^k*z))‖ ≤ 76/33) :
    ‖c‖ + ‖z‖ ≤ 76/33 := by
  rw [norm_real_fixed r]
  rcases le_total 0 c.re with h|h
  · obtain ⟨k,_,l⟩ := triangle_peak hu nz
    have b := (Complex.re_le_norm _).trans (bound k)
    rw [Complex.add_re,Complex.add_re,Complex.conj_re] at b
    rw [abs_of_nonneg h]
    linarith
  · obtain ⟨k,_,l⟩ := triangle_peak hu (neg_ne_zero.mpr nz)
    rw [norm_neg,mul_neg,Complex.neg_re] at l
    have b := (abs_le.mp ((Complex.abs_re_le_norm _).trans (bound k))).1
    rw [Complex.add_re,Complex.add_re,Complex.conj_re] at b
    rw [abs_of_nonpos h]
    linarith

end CatLib.CyclotomicMean
