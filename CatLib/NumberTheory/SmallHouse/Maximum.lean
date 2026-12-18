/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:29:45 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Trace
public import CatLib.LinearAlgebra.KroneckerCosine
public import CatLib.NumberTheory.CyclotomicOutliers.Orbit
public import CatLib.NumberTheory.CyclotomicIntegerCriterion

/-! # The maximum modulus of a cyclotomic integer -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

variable {z : ℂ} {d : ℝ}

theorem conductor (h : IsCyclotomicInteger z) : ∃ n, 0 < n ∧ z ∈ R n := by
  obtain ⟨n,ζ,pos,prim,hz⟩ := h
  have sub : ({ζ} : Set ℂ) ⊆ {u : ℂ | u ^ n = 1} := Set.singleton_subset_iff.mpr prim.pow_eq_one
  have le : Algebra.adjoin ℤ ({ζ} : Set ℂ) ≤ R n := Algebra.adjoin_mono sub
  exact ⟨n,pos,le hz⟩

/-- If the house is below two, it is a cosine. The element itself may
be nonreal. The endpoint two must be allowed separately. -/
theorem house_cos (h : IsCyclotomicInteger z) (hd : ‖z‖ = d)
    (maximal : ∀ σ : Aut, ‖σ z‖ ≤ d) (small : d < 2) :
    ∃ k : ℕ, 2 ≤ k ∧ d = 2 * Real.cos (Real.pi/k) := by
  obtain ⟨n,pos,hz⟩ := conductor h
  have int := integral pos (mul_mem hz (conj_mem hz))
  have dp := (norm_nonneg _).trans_eq hd
  have e : ((d^2 : ℝ) : ℂ) = z * conj z := by
    rw [← hd,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  obtain ⟨k,hk,hk'⟩ := kronecker_max_root _ (minpoly.monic int) (sq_nonneg d)
    (by nlinarith only [dp,small]) (by rw [e,minpoly.aeval]) (fun w hw => by
      obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root int hw
      exact ⟨‖σ z‖^2,sq_nonneg ‖σ z‖,pow_le_pow_left₀ (norm_nonneg (σ z)) (maximal σ) 2,
        (norm_sq_cast pos hz σ).symm⟩)
  have kp : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have c : 0 ≤ Real.cos (Real.pi/k) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · exact le_trans (by linarith [Real.pi_pos]) (by positivity : 0 ≤ Real.pi / k)
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) kp
  exact ⟨k,hk,(sq_eq_sq₀ dp (by positivity)).mp hk'⟩

end CatLib.CyclotomicMean
