/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:03:58 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A trace gap for totally positive algebraic integers -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Supporting lines at one half and two suffice for a strict four-thirds bound. -/
theorem log_gap {x : ℝ} (hx : 0 < x) (ne : x ≠ 1) :
    10 * Real.log x + 6 * Real.log |x-1| < 11*x - 15 := by
  rcases lt_or_gt_of_ne ne with h|h
  · have a := Real.log_le_sub_one_of_pos (show 0 < 2*x by positivity)
    have b := Real.log_le_sub_one_of_pos (show 0 < 2*(1-x) by linarith)
    rw [Real.log_mul (by norm_num) hx.ne'] at a
    rw [Real.log_mul (by norm_num) (by linarith)] at b
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    linarith [Real.log_two_gt_d9]
  · have a := Real.log_le_sub_one_of_pos (show 0 < x/2 by positivity)
    have b := Real.log_le_sub_one_of_pos (sub_pos.mpr h)
    rw [Real.log_div hx.ne' (by norm_num)] at a
    rw [abs_of_pos (sub_pos.mpr h)]
    linarith [Real.log_two_lt_d9]

variable {I : Type*} {s : Finset I} (x : I → ℝ)

theorem trace_gap (sn : s.Nonempty) (hp : ∀ i ∈ s, 0 < x i) (hne : ∀ i ∈ s, x i ≠ 1)
    (a : 1 ≤ ∏ i ∈ s, x i) (b : 1 ≤ ∏ i ∈ s, |x i-1|) :
    15 * (s.card:ℝ) < 11 * ∑ i ∈ s, x i := by
  have l := Real.log_nonneg a
  have r := Real.log_nonneg b
  rw [Real.log_prod (fun i hi => (hp i hi).ne')] at l
  rw [Real.log_prod (fun i hi => abs_ne_zero.mpr (sub_ne_zero.mpr (hne i hi)))] at r
  have h := Finset.sum_lt_sum_of_nonempty sn fun i hi => log_gap (hp i hi) (hne i hi)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at h
  linarith

theorem product_ge_one (int : ∀ i ∈ s, IsIntegral ℤ (x i : ℂ))
    (ne : ∀ i ∈ s, x i ≠ 0)
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm I, (∀ i, i ∈ s ↔ π i ∈ s) ∧
      ∀ i, σ (x i : ℂ) = (x (π i) : ℂ)) :
    1 ≤ ∏ i ∈ s, |x i| := by
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (∏ i ∈ s, (x i : ℂ)) = ∏ i ∈ s, (x i : ℂ) := by
    obtain ⟨π,h,e⟩ := orbit σ
    rw [map_prod]
    exact Finset.prod_equiv π h fun i _ => e i
  obtain ⟨z,hz⟩ := integer_of_fixed_complex (IsIntegral.prod _ int) fixed
  have nz : z ≠ 0 := by
    intro e
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => Complex.ofReal_ne_zero.mpr (ne i hi))
      (hz.symm.trans (by simp [e]))
  have h := congrArg norm hz
  simp only [Complex.norm_intCast,norm_prod,Complex.norm_real,Real.norm_eq_abs] at h
  rw [← h]
  exact_mod_cast Int.one_le_abs nz

/-- A nonempty Galois-stable collection of positive algebraic integers different
from one contributes strictly more than 15/11 per element on average. -/
theorem stable_trace_gap (sn : s.Nonempty) (hp : ∀ i ∈ s, 0 < x i)
    (hne : ∀ i ∈ s, x i ≠ 1) (int : ∀ i ∈ s, IsIntegral ℤ (x i : ℂ))
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm I, (∀ i, i ∈ s ↔ π i ∈ s) ∧
      ∀ i, σ (x i : ℂ) = (x (π i) : ℂ)) :
    15 * (s.card:ℝ) < 11 * ∑ i ∈ s, x i := by
  apply trace_gap x sn hp hne
  · exact (product_ge_one x int (fun i hi => (hp i hi).ne') orbit).trans_eq
      (Finset.prod_congr rfl fun i hi => abs_of_pos (hp i hi))
  · refine product_ge_one (fun i => x i - 1) ?_
      (fun i hi => sub_ne_zero.mpr (hne i hi)) ?_
    · intro i hi
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      exact (int i hi).sub isIntegral_one
    · intro σ
      obtain ⟨π,h,e⟩ := orbit σ
      exact ⟨π,h,fun i => by simp [e i]⟩

end CatLib.Codegree
