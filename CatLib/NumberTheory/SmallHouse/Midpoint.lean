/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:10:47 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Opposite

/-! # A quarter-turn leaves no constant summand -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n : ℕ} {x y c z : ℂ}

theorem norm_real_fixed (r : conj x = x) : ‖x‖ = |x.re| := by
  have h := congrArg Complex.im r
  rw [Complex.conj_im] at h
  exact (Complex.abs_re_eq_norm.mpr (by linarith)).symm

theorem midpoint (r : conj c = c) (s : conj y = y) (b : ℝ)
    (h : ‖c+y‖ ≤ b) (l : ‖c-y‖ ≤ b) : ‖c‖ + ‖y‖ ≤ b := by
  rw [norm_real_fixed r,norm_real_fixed s]
  have a := (Complex.abs_re_le_norm _).trans h
  have d := (Complex.abs_re_le_norm _).trans l
  rw [Complex.add_re,abs_le] at a
  rw [Complex.sub_re,abs_le] at d
  rcases le_total 0 c.re with h|h <;> rcases le_total 0 y.re with g|g <;>
    simp only [abs_of_nonneg,abs_of_nonpos,h,g] <;> linarith

private theorem zero_shift {a b t v : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b)
    (h : a + t ≤ 76/33) (l : a + v ≤ 76/33)
    (tn : 0 ≤ t) (vn : 0 ≤ v) (e : t^2+v^2 = 4*b^2) (big : 1 ≤ a*b) : False := by
  have less : 2*b^2 ≤ (76/33-a)^2 := by
    linarith [pow_le_pow_left₀ tn (by linarith : t ≤ 76/33-a) 2,
      pow_le_pow_left₀ vn (by linarith : v ≤ 76/33-a) 2]
  have p : 7/5*b ≤ 76/33-a :=
    (sq_le_sq₀ (by positivity) (by linarith)).mp (by nlinarith [sq_nonneg b])
  nlinarith [sq_nonneg (a-7/5*b),pow_le_pow_left₀ (by positivity)
    (show a+7/5*b ≤ 76/33 by linarith) 2]

theorem Small.no_shift (small : Small x) (pos : 0 < n) (hc : c ∈ R n) (hz : z ∈ R n)
    (hy : y ∈ R n) (rc : conj c = c) (ry : conj y = y) (nz : z ≠ 0)
    (e : x = c+y) (τ : Aut) (sign : τ c = c ∨ τ c = -c) (ρ : Aut) (same : ρ c = c) (neg : ρ y = -y)
    (sum : y^2 + τ y^2 = 4*(z*conj z)) : c = 0 := by
  have bound (σ : Aut) : ‖σ c‖ + ‖σ y‖ ≤ 76/33 := by
    apply midpoint (by rw [conj_comm pos hc,rc]) (by rw [conj_comm pos hy,ry])
    · simpa only [e,map_add] using small.bound σ
    · have h := small.bound (ρ.trans σ)
      change ‖σ (ρ x)‖ ≤ _ at h
      rw [e,map_add,same,neg,map_add,map_neg,← sub_eq_add_neg] at h
      exact h
  by_contra cne
  obtain ⟨σ,big⟩ := large_embedding pos (mul_mem hc hz) (mul_ne_zero cne nz)
  rw [map_mul,norm_mul] at big
  have l := bound (τ.trans σ)
  change ‖σ (τ c)‖ + ‖σ (τ y)‖ ≤ 76/33 at l
  rw [show ‖σ (τ c)‖ = ‖σ c‖ by rcases sign with h|h <;> simp [h]] at l
  refine zero_shift (norm_nonneg _) (norm_nonneg _) (bound σ) l (norm_nonneg _)
    (norm_nonneg _) ?_ big
  apply Complex.ofReal_injective
  have v : conj (τ y) = τ y := by rw [conj_comm pos hy,ry]
  have w : τ y ∈ R n := aut_mem hy τ
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,norm_sq_cast pos hy,
    norm_sq_cast pos w,norm_sq_cast pos hz,ry,v,← sq,← sq,← map_add,sum,map_mul,map_ofNat]

end CatLib.CyclotomicMean
