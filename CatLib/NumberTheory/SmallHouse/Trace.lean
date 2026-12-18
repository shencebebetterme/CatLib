/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:27:42 +08:00
-/
module

public import CatLib.NumberTheory.TraceGap
public import CatLib.NumberTheory.CyclotomicMean

/-! # A three-polynomial certificate for the small-house trace bound -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ Real.log a + x / a - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  linarith

private theorem certificate {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a b c : ℝ) (m : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a^4 * b^30 * c^5 ≤ (2 : ℝ)^m) :
    4 * Real.log x + 30 * Real.log y + 5 * Real.log z ≤
      m * Real.log 2 + 4 * (x/a - 1) + 30 * (y/b - 1) + 5 * (z/c - 1) := by
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_zpow] at l
  norm_num at l
  linarith [tangent hx ha,tangent hy hb,tangent hz hc]

/-- Tangents at 9/4, 177/50, 17/4 and 53/10. Only the three linear
factors are needed, including at the upper endpoint. -/
theorem log_upper {x : ℝ} (hi : x ≤ (76/33)^2)
    (h3 : x ≠ 3) (h4 : x ≠ 4) (h5 : x ≠ 5) :
    4 * Real.log |x-4| + 30 * Real.log |x-5| + 5 * Real.log |x-3| + 20*x < 20*(23/6) := by
  have H := certificate (abs_pos.mpr (sub_ne_zero.mpr h4))
    (abs_pos.mpr (sub_ne_zero.mpr h5)) (abs_pos.mpr (sub_ne_zero.mpr h3))
  rcases lt_or_gt_of_ne h3 with a|a
  · have l := H (7/4) (11/4) (3/4) 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_neg (show x-4 < 0 by linarith),abs_of_neg (show x-5 < 0 by linarith),
      abs_of_neg (show x-3 < 0 by linarith)] at l ⊢
    linarith [Real.log_two_lt_d9]
  rcases lt_or_gt_of_ne h4 with b|b
  · have l := H (23/50) (73/50) (27/50) 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_neg (show x-4 < 0 by linarith),abs_of_neg (show x-5 < 0 by linarith),
      abs_of_pos (sub_pos.mpr a)] at l ⊢
    linarith [Real.log_two_lt_d9]
  rcases lt_or_gt_of_ne h5 with d|d
  · have l := H (1/4) (3/4) (5/4) (-18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_pos (sub_pos.mpr b),abs_of_neg (show x-5 < 0 by linarith),
      abs_of_pos (sub_pos.mpr a)] at l ⊢
    linarith [Real.log_two_gt_d9]
  · have l := H (13/10) (3/10) (23/10) (-44) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_pos (sub_pos.mpr b),abs_of_pos (sub_pos.mpr d),
      abs_of_pos (sub_pos.mpr a)] at l ⊢
    linarith [Real.log_two_gt_d9]


variable {I : Type*} {s : Finset I} (x : I → ℝ)

/-- A Galois-stable multiset of real algebraic integers bounded by (76/33)²
has small average if it avoids 3, 4 and 5. -/
theorem trace_upper (sn : s.Nonempty) (hi : ∀ i ∈ s, x i ≤ (76/33)^2)
    (h3 : ∀ i ∈ s, x i ≠ 3) (h4 : ∀ i ∈ s, x i ≠ 4) (h5 : ∀ i ∈ s, x i ≠ 5)
    (int : ∀ i ∈ s, IsIntegral ℤ (x i : ℂ))
    (orbit : ∀ σ : Aut, ∃ π : Equiv.Perm I, (∀ i, i ∈ s ↔ π i ∈ s) ∧
      ∀ i, σ (x i : ℂ) = (x (π i) : ℂ)) :
    (∑ i ∈ s, x i) < 23/6 * s.card := by
  have nonneg (a : ℕ) (ne : ∀ i ∈ s, x i ≠ a) :
      0 ≤ ∑ i ∈ s, Real.log |x i - a| := by
    rw [← Real.log_prod (fun i hi => abs_ne_zero.mpr (sub_ne_zero.mpr (ne i hi)))]
    apply Real.log_nonneg
    refine Codegree.product_ge_one (fun i => x i - a) ?_
      (fun i hi => sub_ne_zero.mpr (ne i hi)) ?_
    · intro i hi
      rw [Complex.ofReal_sub,Complex.ofReal_natCast]
      exact (int i hi).sub (isIntegral_natCast a)
    · intro σ
      obtain ⟨π,h,e⟩ := orbit σ
      exact ⟨π,h,fun i => by simp [e i]⟩
  have l := nonneg 3 (by simpa using h3)
  have m := nonneg 4 (by simpa using h4)
  have r := nonneg 5 (by simpa using h5)
  norm_num at l m r
  have h := sum_lt_sum_of_nonempty sn fun i h => log_upper (hi i h) (h3 i h) (h4 i h) (h5 i h)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,Real.log_abs] at h
  linarith

open scoped ComplexConjugate

variable {n : ℕ} {z : ℂ}

theorem aut_mem (hz : z ∈ R n) (σ : Aut) : σ z ∈ R n := by
  induction hz using Algebra.adjoin_induction with
  | mem u hu => exact root_mem (by rw [← map_pow,show u^n = 1 from hu,map_one])
  | algebraMap i => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b

theorem conj_mem (hz : z ∈ R n) : conj z ∈ R n :=
  aut_mem hz (Complex.conjAe.restrictScalars ℚ)

theorem conj_comm (hn : 0 < n) (hz : z ∈ R n) (σ : Aut) :
    conj (σ z) = σ (conj z) := comm hn (Complex.conjAe.restrictScalars ℚ) σ hz

theorem norm_sq_map (hn : 0 < n) (hz : z ∈ R n) (σ : Aut) :
    (‖σ z‖^2 : ℝ) = (σ (z * conj z)).re := by
  rw [map_mul,← conj_comm hn hz,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem norm_sq_cast (hn : 0 < n) (hz : z ∈ R n) (σ : Aut) :
    ((‖σ z‖^2 : ℝ) : ℂ) = σ (z * conj z) := by
  rw [map_mul,← conj_comm hn hz,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Calegari–Morrison–Snyder, Lemma 5.1.1, also for nonreal cyclotomic integers. -/
theorem Sample.small_mass (A : Sample n) (hz : z ∈ R n) (hi : ∀ σ : Aut, ‖σ z‖ ≤ 76/33)
    (h4 : z * conj z ≠ 4) (h5 : z * conj z ≠ 5) : A.mass z < 23/6 := by
  have ne (a : ℕ) (h : z * conj z ≠ a) (i : Fin A.size) (_ : i ∈ univ) :
      ‖A.g i z‖^2 ≠ (a : ℝ) := by
    intro e
    have e' := norm_sq_cast A.pos hz (A.g i)
    rw [e,Complex.ofReal_natCast,← map_natCast (A.g i)] at e'
    exact h ((A.g i).injective e'.symm)
  by_cases h3 : z * conj z = 3
  · refine lt_of_le_of_lt (A.mass_le (b := 3) ?_) (by norm_num)
    intro σ
    rw [norm_sq_map A.pos hz,h3]
    simp [map_ofNat]
  have hm := mul_mem hz (conj_mem hz)
  have : Nonempty (Fin A.size) := ⟨⟨0,A.nonempty⟩⟩
  rw [mass,div_lt_iff₀ (Nat.cast_pos.mpr A.nonempty)]
  refine lt_of_lt_of_eq (trace_upper (fun i => ‖A.g i z‖^2) univ_nonempty
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi _) _) ?_ ?_ ?_ ?_ ?_) (by simp)
  · simpa using ne 3 (by simpa using h3)
  · simpa using ne 4 (by simpa using h4)
  · simpa using ne 5 (by simpa using h5)
  · intro i _
    rw [norm_sq_cast A.pos hz]
    exact (integral A.pos hm).map ((A.g i).toAlgHom.restrictScalars ℤ)
  · intro σ
    obtain ⟨π,p⟩ := A.perm σ
    refine ⟨π,fun _ => by simp,fun i => ?_⟩
    rw [norm_sq_cast A.pos hz,norm_sq_cast A.pos hz,comm A.pos σ (A.g i) hm,p i _ hm]

end CatLib.CyclotomicMean
