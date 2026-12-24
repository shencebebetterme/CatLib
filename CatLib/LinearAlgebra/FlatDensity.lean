/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:43:17 +08:00
-/
module

public import CatLib.LinearAlgebra.WeightedDual

/-! # Weighted norms of constant-modulus vectors

Using densities covers the operator norm endpoint as well as
finite exponents and requires no choice of a maximizing index.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedLp
open Finset Real
set_option maxHeartbeats 450000
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] {w : I → ℝ} {f : I → E}
    {d : I → ℝ} {a b R r : ℝ} (hw : ∀ i, 0 < w i)

theorem exact_pairing (ha : a ∈ Set.Icc (0 : ℝ) 1) (hd : ∀ i, 0 ≤ d i)
    (ht : ∑ i, w i * d i = 1) (e : ∀ i, ‖f i‖ = R * d i ^ a) :
    (∑ i, w i * ‖f i‖ * d i ^ (1-a)) = R := by
  conv_rhs => rw [← mul_one R,← ht,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have v := rpow_add_of_nonneg (hd i) ha.1 (sub_nonneg.mpr ha.2)
  rw [add_sub_cancel,rpow_one] at v
  rw [e]
  conv_rhs => rw [v]
  ring

include hw

theorem density_pairing_le (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hd : Density w d) (f : I → E) :
    ∑ i, w i * ‖f i‖ * d i ^ (1-a) ≤ lp w a f := by
  obtain ⟨v,hv,h⟩ := density hw ha.1 f
  refine le_trans ?_ (mul_le_of_le_one_right (lp_nonneg hw _ _)
    (density_bound hw hv hd ha.1 ha.2))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i) (hw _).le)
    (rpow_nonneg (hd.1 _) _)).trans_eq (by ring)

theorem lp_flat (ha : 0 < a) (hd : ∀ i, 0 ≤ d i) (ht : ∑ i, w i*d i = 1)
    (e : ∀ i, ‖f i‖ = lp w a f * d i ^ a)
    (hr : 0 < r) (h : ∀ i, 0 < d i → d i = r) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lp w b f = lp w a f * r ^ (a-b) := by
  have p := mul_nonneg (lp_nonneg hw a f) (rpow_nonneg hr.le (a-b))
  have l (i : I) (k : 0 < d i) :
      ‖f i‖ = lp w a f * r ^ (a-b) * d i ^ b := by
    rw [e,h i k,mul_assoc,← rpow_add hr,sub_add_cancel]
  have z (i : I) (k : d i = 0) : ‖f i‖ = 0 := by rw [e,k,zero_rpow ha.ne',mul_zero]
  apply le_antisymm
  · refine lp_le_of_density hw hb p ⟨hd,ht.le⟩ fun i => ?_
    rcases (hd i).eq_or_lt with k|k
    · rw [z i k.symm]
      exact mul_nonneg p (rpow_nonneg (hd i) _)
    exact (l i k).le
  refine le_trans (le_of_eq ?_) (density_pairing_le hw hb ⟨hd,ht.le⟩ f)
  conv_lhs => rw [← mul_one (lp w a f * r ^ (a-b)),← ht,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases (hd i).eq_or_lt with k|k
  · rw [z i k.symm,← k,mul_zero,mul_zero,zero_mul]
  rw [l i k]
  have j : d i ^ b * d i ^ (1-b) = d i := by rw [← rpow_add k,add_sub_cancel,rpow_one]
  conv_lhs => rw [← j]
  ring

end CatLib.WeightedLp
