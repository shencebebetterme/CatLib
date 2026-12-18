/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:09:47 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Rotation

/-! # Conjugate squares with a small integral half-difference -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n : ℕ} {x z : ℂ}

theorem Small.square_cast (small : Small x) (pos : 0 < n) (hx : x ∈ R n) (σ : Aut) :
    ((‖σ x‖^2:ℝ) : ℂ) = σ (x^2) := by
  rw [norm_sq_cast pos hx,small.real,sq]

theorem Small.sq_le (small : Small x) (σ : Aut) : ‖σ x‖^2 ≤ 16/3 :=
  (pow_le_pow_left₀ (norm_nonneg _) (small.bound σ) 2).trans (by norm_num)

private theorem distance_bound {a b t : ℝ} (h : a+b = 4*t)
    (na : 0 ≤ a) (nb : 0 ≤ b) (ha : a ≤ 16/3) (hb : b ≤ 16/3)
    (ht : t = 2 ∨ t^2-3*t+1 = 0) : |a-2*t| ≤ 4/3 := by
  have e : t ≤ 1/2 ∨ 2 ≤ t := by
    by_contra! l
    rcases ht with e|e
    · linarith
    · nlinarith [mul_pos (sub_pos.mpr l.1) (sub_pos.mpr l.2)]
  rw [abs_le]
  rcases e with l|l <;> constructor <;> linarith

/-- A quarter-turn sends the real coordinate to the imaginary coordinate.
The integral deviation from the mean changes sign, yet its house is below √2. -/
theorem Small.opposite (small : Small x) (pos : 0 < n) (hx : x ∈ R n) (hz : z ∈ R n)
    (nz : z ≠ 0) (τ : Aut) (fix : τ (z*conj z) = z*conj z)
    (sum : x^2 + τ (x^2) = 4*(z*conj z)) :
    (x^2)^2 - 6*x^2 + 4 = 0 := by
  let t := z*conj z
  have mt : t ∈ R n := mul_mem hz (conj_mem hz)
  have e (σ : Aut) : ‖σ x‖^2 + ‖(τ.trans σ) x‖^2 = 4 * ‖σ z‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,small.square_cast pos hx,
      small.square_cast pos hx,norm_sq_cast pos hz]
    change σ (x^2) + σ (τ (x^2)) = 4 * σ t
    rw [← map_add,sum,map_mul,map_ofNat]
  have lt (σ : Aut) : ‖σ z‖^2 ≤ 8/3 := by
    linarith [e σ,small.sq_le σ,small.sq_le (τ.trans σ)]
  have cases : t = 2 ∨ t^2-3*t+1 = 0 := by
    apply (small_modulus pos hz nz lt).resolve_left
    intro one
    have q := e (AlgEquiv.refl)
    have v : ‖z‖^2 = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,Complex.ofReal_inj] at one
      exact one
    change ‖x‖^2 + ‖τ x‖^2 = 4 * ‖z‖^2 at q
    nlinarith [small.big,sq_nonneg ‖τ x‖]
  have bound (σ : Aut) : ‖σ (x^2-2*t)‖ ≤ 4/3 := by
    have spec : ‖σ z‖^2 = 2 ∨ (‖σ z‖^2)^2-3*‖σ z‖^2+1 = 0 := by
      have id : ((‖σ z‖^2:ℝ) : ℂ) = σ t := norm_sq_cast pos hz σ
      rcases cases with h|h
      · left
        apply Complex.ofReal_injective
        rw [id,h,map_ofNat,Complex.ofReal_ofNat]
      right
      apply Complex.ofReal_injective
      push_cast at id ⊢
      rw [id]
      simpa [map_ofNat] using congrArg σ h
    have cast : σ (x^2-2*t) = ((‖σ x‖^2 - 2*‖σ z‖^2:ℝ) : ℂ) := by
      rw [map_sub,map_mul,map_ofNat,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
        small.square_cast pos hx,norm_sq_cast pos hz]
    rw [cast,Complex.norm_real,Real.norm_eq_abs]
    exact distance_bound (e σ) (sq_nonneg _) (sq_nonneg _) (small.sq_le σ)
      (small.sq_le (τ.trans σ)) spec
  have eq : x^2 = 2*t := by
    by_contra ne
    let y := x^2-2*t
    have my : y ∈ R n := sub_mem (pow_mem hx 2) (mul_mem (by simp : (2:ℂ) ∈ R n) mt)
    have r : conj y = y := by simp [y,t,small.real,mul_comm,map_ofNat]
    have unit : y * conj y = 1 := by
      by_contra no
      obtain ⟨σ,h⟩ := large_squared pos my (sub_ne_zero.mpr ne) no
      change 2 ≤ ‖σ (x^2-2*t)‖^2 at h
      nlinarith [bound σ,norm_nonneg (σ (x^2-2*t))]
    rw [r,← sq] at unit
    have same : τ y = y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (unit.trans (one_pow 2).symm) with h|h <;> simp [h]
    apply ne
    unfold y t at same
    rw [map_sub,map_mul,map_ofNat,fix] at same
    unfold t
    linear_combination (sum - same) / 2
  rw [eq]
  rcases cases with h|h
  · have v := congrArg (fun t : ℂ => ‖t‖) (show x^2 = 4 by rw [eq,h]; norm_num)
    rw [norm_pow] at v
    norm_num at v
    exfalso
    nlinarith [small.big]
  · linear_combination 4*h

end CatLib.CyclotomicMean
