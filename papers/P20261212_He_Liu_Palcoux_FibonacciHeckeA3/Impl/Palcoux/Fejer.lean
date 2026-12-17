/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Mass

/-! # Bounding each residual multiplicity by the first two moments

A degree-two Fejér polynomial excludes squared weight four on the
five-primary part. On the two-primary part the first moment suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

variable {L : Type*} [Fintype L]

section Weight
variable (s : Finset L) (w : L → ℤ) (t : L → ℂ)
    (nonneg : ∀ i ∈ s, 0 ≤ w i) (norm : ∀ i, ‖t i‖ = 1)
    (one : ∑ i ∈ s, (w i : ℂ) * t i = 0)

omit [Fintype L] in
private theorem project (i : L) (n : ℕ) (eq : ∑ j ∈ s, (w j : ℂ) * t j ^ n = 0) :
    ∑ j ∈ s, (w j : ℝ) * ((t j * conj (t i)) ^ n).re = 0 := by
  have E : ∑ j ∈ s, (w j : ℂ) * (t j * conj (t i)) ^ n = 0 := by
    simp only [mul_pow,← mul_assoc,← Finset.sum_mul,eq,zero_mul]
  simpa only [Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re E

include nonneg norm one
omit [Fintype L] in
theorem bound_one (i : L) (hi : i ∈ s) : 2 * w i ≤ ∑ j ∈ s, w j := by
  let r j := (t j * conj (t i)).re
  have h : ∑ j ∈ s, (w j : ℝ) * r j = 0 := by
    simpa only [r,pow_one] using project s w t i 1 (by simpa using one)
  have pos (j) (hj : j ∈ s) : 0 ≤ (w j : ℝ) * (1 + r j) := by
    apply mul_nonneg (by exact_mod_cast nonneg j hj)
    have a := Complex.abs_re_le_norm (t j * conj (t i))
    rw [norm_mul,Complex.norm_conj,norm,norm,mul_one] at a
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp a).1
  have v := Finset.single_le_sum pos hi
  have ri : r i = 1 := by
    dsimp [r]; rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm,one_pow,Complex.ofReal_re]
  rw [ri] at v
  simp only [mul_add,mul_one,Finset.sum_add_distrib,h,add_zero,← Int.cast_sum] at v
  rw [two_mul]
  exact_mod_cast v

omit [Fintype L] in
theorem bound_two (two : ∑ i ∈ s, (w i : ℂ) * t i ^ 2 = 0)
    (i : L) (hi : i ∈ s) : 9 * w i ≤ 3 * ∑ j ∈ s, w j := by
  let z j := t j * conj (t i)
  have h : ∑ j ∈ s, (w j : ℝ) * (z j).re = 0 := by
    simpa only [z,pow_one] using project s w t i 1 (by simpa using one)
  have k : ∑ j ∈ s, (w j : ℝ) * (z j ^ 2).re = 0 := project s w t i 2 two
  have pos (j) (hj : j ∈ s) : 0 ≤ 3 * (w j : ℝ) + 4 * ((w j : ℝ) * (z j).re) +
      2 * ((w j : ℝ) * (z j ^ 2).re) := by
    have eq : (z j).re * (z j).re + (z j).im * (z j).im = 1 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
      dsimp only [z]
      rw [norm_mul,Complex.norm_conj,
        norm,norm,mul_one,one_pow]
    have p := mul_nonneg (show (0 : ℝ) ≤ w j by exact_mod_cast nonneg j hj)
      (sq_nonneg (1 + 2*(z j).re))
    rw [sq,Complex.mul_re (z j) (z j)]
    linear_combination p + 2 * (w j : ℝ) * eq
  have v := Finset.single_le_sum pos hi
  have zi : z i = 1 := by
    dsimp [z]; rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm,one_pow,Complex.ofReal_one]
  rw [zi] at v
  simp only [one_pow,Complex.one_re,Finset.sum_add_distrib,← Finset.mul_sum,h,k,
    ← Int.cast_sum] at v
  have r : (9 : ℝ) * w i ≤ 3 * ((∑ j ∈ s, w j : ℤ) : ℝ) := by linarith
  exact_mod_cast r
end Weight

namespace Modal
variable (d : Modal L)

theorem rest_gamma_twist_two :
    ∑ i ∈ d.rest, ((d.gamma i ^ 2 : ℤ) : ℂ) * d.t i ^ 2 = 0 := by
  obtain ⟨e,t⟩ := d.gamma_support
  obtain ⟨σ,s⟩ := CyclotomicProjection.power_automorphism (show 0 < 5^e by positivity)
    (show Nat.Coprime (5^e) 2 from (by decide : Nat.Coprime 5 2).pow_left _)
  have h := congrArg σ d.rest_gamma_twist
  rw [map_sum,map_zero] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_intCast]
  by_cases hg : d.gamma i = 0
  · simp [hg]
  rw [s _ (t _ hg)]

theorem kind_bound (i : L) : d.kind i < 12 := by
  by_cases hi : d.kind i ≤ 4
  · exact lt_of_le_of_lt hi (by decide)
  have hr : i ∈ d.rest := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hi⟩
  have b := bound_one d.rest (fun j => d.beta j ^ 2) d.t (fun _ _ => sq_nonneg _)
    d.t_norm d.rest_beta_twist i hr
  have c := bound_two d.rest (fun j => d.gamma j ^ 2) d.t (fun _ _ => sq_nonneg _)
    d.t_norm d.rest_gamma_twist d.rest_gamma_twist_two i hr
  rw [d.rest_beta,d.kb] at b
  rw [d.rest_gamma,d.kc] at c
  exact (show ∀ k : Kind, 2 * K.b k ^ 2 ≤ 4 → 9 * K.c k ^ 2 ≤ 3 * 10 → k < 12
    by decide +kernel) _ b c

theorem null (k : Kind) (hk : 12 ≤ k) : d.count k = 0 := by
  rw [count,Finset.card_eq_zero]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    (d.kind_bound i).not_ge ((d.fiber_iff i k).mp hi ▸ hk)

theorem empty_counts :
    d.count 12 = 0 ∧ d.count 13 = 0 ∧ d.count 14 = 0 ∧ d.count 15 = 0 ∧
    d.count 16 = 0 ∧ d.count 17 = 0 :=
  ⟨d.null _ (by decide),d.null _ (by decide),d.null _ (by decide),d.null _ (by decide),
    d.null _ (by decide),d.null _ (by decide)⟩

theorem empty_phases (n : ℕ) :
    d.phase 12 n = 0 ∧ d.phase 13 n = 0 ∧ d.phase 14 n = 0 ∧ d.phase 15 n = 0 ∧
    d.phase 16 n = 0 ∧ d.phase 17 n = 0 :=
  ⟨d.phase_zero (d.null _ (by decide)) _,d.phase_zero (d.null _ (by decide)) _,
    d.phase_zero (d.null _ (by decide)) _,d.phase_zero (d.null _ (by decide)) _,
    d.phase_zero (d.null _ (by decide)) _,d.phase_zero (d.null _ (by decide)) _⟩

theorem imaginary_count : d.count 5 = 4 := by
  obtain ⟨a,b,c,e⟩ := d.primary_count
  obtain ⟨f,g,h,i,j,k⟩ := d.empty_counts
  have s := (d.fiber_sum (fun k => K.b k ^ 2)).symm
  simp only [← d.kb,d.beta_norm] at s
  norm_num [Fin.sum_univ_succ,K.b,K.p,K.v,K.z,a,b,c,e,f,g,h,i,j,k,d.y_count,nsmul_eq_mul] at s
  omega

theorem gamma_count : d.count 6 + d.count 7 + d.count 8 + d.count 9 = 10 := by
  obtain ⟨a,b,c,e⟩ := d.primary_count
  obtain ⟨f,g,h,i,j,k⟩ := d.empty_counts
  have s := (d.fiber_sum (fun k => K.c k ^ 2)).symm
  simp only [← d.kc,d.gamma_norm] at s
  norm_num [Fin.sum_univ_succ,K.c,K.p,K.v,K.z,K.h,a,b,c,e,f,g,h,i,j,k,d.y_count,nsmul_eq_mul] at s
  omega

theorem gamma_v : (d.count 7 : ℤ) - d.count 8 + 2 * d.count 9 = 5 := by
  obtain ⟨a,b,c,e⟩ := d.primary_count
  obtain ⟨f,g,h,i,j,k⟩ := d.empty_counts
  have s := (d.fiber_sum (fun k => K.c k * K.v k)).symm
  have zero : ∑ i, d.gamma i * d.v i = 0 := by
    simp only [Data.gamma,Data.m,Data.v,Data.z,Data.h,sub_mul,add_mul,mul_assoc,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,d.gram_int]
    norm_num [G]
  simp only [← d.kc,← d.kv,zero] at s
  norm_num [Fin.sum_univ_succ,K.c,K.p,K.v,K.z,K.h,a,b,c,e,f,g,h,i,j,k,d.y_count,nsmul_eq_mul] at s
  omega

end Modal
end Palcoux
end CatLib.MoritaClassification
