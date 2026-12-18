/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:43:38 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Peak

/-! # A single conjugate pair of varying terms -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {p n : ℕ} {u c z : ℂ}

private theorem aligned (hu : IsPrimitiveRoot u p) (hp : 5 ≤ p)
    (nc : conj c = c) (pos : 0 ≤ c.re) (big : 1 ≤ ‖z*c‖) :
    ∃ k < p, (10 ≤ p → k ≠ 0) ∧
      76/33 < ‖c + u^k*z + conj (u^k*z)‖ := by
  have im := congrArg Complex.im nc
  rw [Complex.conj_im] at im
  have r : ‖c‖ = c.re := (Complex.abs_re_eq_norm.mpr (by linarith : c.im = 0)).symm.trans
    (abs_of_nonneg pos)
  have nz : z ≠ 0 := by intro e; norm_num [e] at big
  obtain ⟨k,hk,ne,h⟩ := projection_peak hu hp nz
  refine ⟨k,hk,ne,lt_of_lt_of_le ?_ (Complex.re_le_norm _)⟩
  rw [Complex.add_re,Complex.add_re,Complex.conj_re]
  rw [norm_mul,r] at big
  have lower : 76/33 < c.re + 4/3*‖z‖ := by
    by_contra! h
    have q := pow_le_pow_left₀ (by positivity) h 2
    nlinarith [sq_nonneg (c.re - 4/3*‖z‖)]
  linarith

private theorem shifted (hu : IsPrimitiveRoot u p) (hp : 5 ≤ p)
    (nc : conj c = c) (big : 1 ≤ ‖z*c‖) :
    ∃ k < p, (10 ≤ p → k ≠ 0) ∧
      76/33 < ‖c + u^k*z + conj (u^k*z)‖ := by
  rcases le_total 0 c.re with pos|neg
  · exact aligned hu hp nc pos big
  obtain ⟨k,hk,ne,h⟩ := aligned (z := -z) (c := -c) hu hp (by simp [nc])
    (by simp [neg]) (by simpa using big)
  refine ⟨k,hk,ne,?_⟩
  rw [mul_neg,map_neg,← neg_add,← neg_add,norm_neg] at h
  exact h

private theorem centered (hu : IsPrimitiveRoot u p) (prime : p.Prime) (hp : 5 ≤ p)
    (big : 2 ≤ ‖z‖^2) :
    ∃ k < p, (10 ≤ p → k ≠ 0) ∧
      76/33 < ‖u^k*z + conj (u^k*z)‖ := by
  have cop : Nat.Coprime 2 p := (prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm
  have nz : z^2 ≠ 0 := by intro h; rw [← norm_pow,h,norm_zero] at big; norm_num at big
  obtain ⟨k,hk,ne,h⟩ := projection_peak (hu.pow_of_coprime 2 cop) hp nz
  rw [norm_pow,pow_right_comm,← mul_pow] at h
  let w := u^k*z
  have e : ‖w‖^2 = ‖z‖^2 := by
    simp [w,Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one prime.ne_zero]
  have s : ‖w + conj w‖^2 = 2*‖w‖^2 + 2*(w^2).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im,show w^2 = w*w from pow_two _,Complex.mul_re]
    ring
  refine ⟨k,hk,ne,?_⟩
  change 76/33 < ‖w + conj w‖
  apply (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp
  rw [s,e]
  change 2 * ‖z‖^2 < 3 * (w^2).re at h
  linarith

/-- If the Galois orbit contains all the indicated translates, a nonzero
conjugate pair must have unit modulus and no constant term. -/
theorem pair_rigidity (hn : 0 < n) (hc : c ∈ R n) (real : conj c = c)
    (hz : z ∈ R n) (nz : z ≠ 0) (hu : IsPrimitiveRoot u p) (prime : p.Prime) (hp : 5 ≤ p)
    (bound : ∀ σ : Aut, ∀ k < p, (10 ≤ p → k ≠ 0) →
      ‖σ c + σ u ^k * σ z + conj (σ u ^k * σ z)‖ ≤ 76/33) :
    c = 0 ∧ ‖z‖ = 1 := by
  have zero : c = 0 := by
    by_contra ne
    obtain ⟨σ,h⟩ := large_embedding hn (mul_mem hz hc) (mul_ne_zero nz ne)
    rw [map_mul] at h
    obtain ⟨k,hk,ok,l⟩ := shifted (hu.map_of_injective σ.injective) hp
      (by rw [conj_comm hn hc,real]) h
    exact (bound σ k hk ok).not_gt l
  refine ⟨zero,?_⟩
  by_cases one : z * conj z = 1
  · rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,Complex.ofReal_inj] at one
    nlinarith [norm_nonneg z]
  obtain ⟨σ,h⟩ := large_squared hn hz nz one
  obtain ⟨k,hk,ok,l⟩ := centered (hu.map_of_injective σ.injective) prime hp h
  exact (l.not_ge (by simpa [zero] using bound σ k hk ok)).elim

end CatLib.CyclotomicMean
