/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:42:28 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # A rational projection estimate for a punctured regular polygon -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {u z : ℂ}

private def weight (t : ℝ) := 2 * (3*t-2) * (t+1) * (2*t+1)^2

private theorem fourier (hz : ‖z‖ = 1) :
    weight z.re = 4 + 10*z.re + 11*(z^2).re + 8*(z^3).re + 3*(z^4).re := by
  have e : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  simp only [weight,show z^4 = z^3*z from pow_succ _ _,show z^3 = z^2*z from pow_succ _ _,
    pow_two,Complex.mul_re,Complex.mul_im]
  linear_combination (21*z.re^2 + 24*z.re + 8 - 3*z.im^2) * e

private theorem cancel (hu : IsPrimitiveRoot u p) (d : ℕ) (lo : 0 < d) (hi : d < p) :
    ∑ k ∈ range p, ((u^k*z)^d).re = 0 := by
  have h : ∑ k ∈ range p, (u^d)^k = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hu.pow_ne_one_of_pos_of_lt lo.ne' hi))
    rw [geom_sum_mul,pow_right_comm,hu.pow_eq_one,one_pow,sub_self,zero_mul]
  rw [← Complex.re_sum]
  simp_rw [mul_pow,pow_right_comm u _ d]
  rw [← sum_mul,h,zero_mul,Complex.zero_re]

private theorem positive (hu : IsPrimitiveRoot u p) (hp : 4 ≤ p) (hz : ‖z‖ = 1) :
    ∑ k ∈ range p, weight (u^k*z).re = 4*p + 3*∑ k ∈ range p, ((u^k*z)^4).re := by
  have norm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by omega)
  have term (k : ℕ) := fourier (z := u^k*z) (by simp [norm,hz])
  have l := cancel (z := z) hu 1 (by decide) (by omega)
  simp only [pow_one] at l
  simp only [term,sum_add_distrib,← mul_sum,l,cancel (z := z) hu 2 (by decide) (by omega),
    cancel (z := z) hu 3 (by decide) (by omega),
    sum_const,card_range,nsmul_eq_mul]
  ring

/-- Among p equally spaced translates, one has real part larger than
two thirds of the radius. For p ≥ 10 the starting point may be omitted. -/
theorem projection_peak (hu : IsPrimitiveRoot u p) (hp : 4 ≤ p) (nz : z ≠ 0) :
    ∃ k < p, (10 ≤ p → k ≠ 0) ∧ 2 * ‖z‖ < 3 * (u^k*z).re := by
  let v := z / (‖z‖ : ℂ)
  have pos := norm_pos_iff.mpr nz
  have norm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by omega)
  have unit : ‖v‖ = 1 := by simp [v,pos.ne']
  have b (k : ℕ) : |(u^k*v).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (by simp [norm,unit])
  by_contra! h
  have nonpos (k : ℕ) (hk : k < p) (ok : 10 ≤ p → k ≠ 0) :
      weight (u^k*v).re ≤ 0 := by
    have le : 3 * (u^k*v).re ≤ 2 := by
      rw [show u^k*v = (u^k*z) / (‖z‖ : ℂ) by unfold v; rw [mul_div_assoc],
        Complex.div_ofReal_re,← mul_div_assoc,div_le_iff₀ pos]
      exact h k hk ok
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr le)) (by linarith [(abs_le.mp (b k)).1])) (sq_nonneg _)
  have e := positive hu hp unit
  have pp : (4:ℝ) ≤ p := by exact_mod_cast hp
  by_cases big : 10 ≤ p
  · rw [cancel (z := v) hu 4 (by decide) (by omega)] at e
    have zero : 0 ∈ range p := mem_range.mpr (by omega)
    have rem := sum_nonpos (s := (range p).erase 0) fun k hk =>
      nonpos k (mem_range.mp (mem_of_mem_erase hk)) (fun _ => (mem_erase.mp hk).1)
    rw [← add_sum_erase _ _ zero] at e
    have bound (d : ℕ) : (v^d).re ≤ 1 :=
      (Complex.re_le_norm _).trans_eq (by simp [norm_pow,unit])
    rw [pow_zero,one_mul,fourier unit] at e
    linarith [(Complex.re_le_norm v).trans_eq unit,bound 2,bound 3,bound 4,
      show (10:ℝ) ≤ p by exact_mod_cast big]
  · have rem := sum_nonpos (s := range p) fun k hk =>
      nonpos k (mem_range.mp hk) (fun b => (big b).elim)
    have lb : -(p:ℝ) ≤ ∑ k ∈ range p, ((u^k*v)^4).re := by
      have a := sum_le_sum (s := range p) fun k _ =>
        (abs_le.mp ((Complex.abs_re_le_norm ((u^k*v)^4)).trans_eq
          (by simp [norm,unit] : ‖(u^k*v)^4‖ = 1))).1
      simpa using a
    linarith

open scoped ComplexConjugate
variable {n : ℕ}

theorem large_embedding (pos : 0 < n) (hz : z ∈ R n) (nz : z ≠ 0) :
    ∃ σ : Aut, 1 ≤ ‖σ z‖ := by
  obtain ⟨A⟩ := sample pos
  have : Nonempty (Fin A.size) := ⟨⟨0,A.nonempty⟩⟩
  by_contra! h
  have less := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ =>
    pow_lt_one₀ (norm_nonneg _) (h (A.g i)) (by decide : (2:ℕ) ≠ 0))
  have b := A.one_le_mass hz nz
  rw [Sample.mass,le_div_iff₀ (Nat.cast_pos.mpr A.nonempty)] at b
  simp at less
  linarith

theorem large_squared (pos : 0 < n) (hz : z ∈ R n) (nz : z ≠ 0) (ne : z * conj z ≠ 1) :
    ∃ σ : Aut, 2 ≤ ‖σ z‖^2 := by
  obtain ⟨σ,h⟩ := large_embedding pos (sub_mem (mul_mem hz (conj_mem hz)) (one_mem _))
    (sub_ne_zero.mpr ne)
  rw [map_sub,map_one,← norm_sq_cast pos hz,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,le_abs] at h
  exact ⟨σ,by rcases h with l|l <;> linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    ((_root_.map_ne_zero σ).mpr nz))]⟩

end CatLib.CyclotomicMean
