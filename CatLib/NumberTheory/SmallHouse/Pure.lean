/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:44:23 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Eleven

/-! # Separating the two summands over the odd conductor -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m : ℕ} {x : ℂ}

private theorem Small.separate (s : Small x) (hm : 0 < m) (hx : x ∈ R m)
    (τ : Aut) {z : ℂ} (hz : z ∈ R m) (diff : 4*z = x^2-(τ x)^2)
    (neg : τ z = -z) : z = 0 := by
  have real : conj z = z := by
    have h := congrArg (starRingEnd ℂ) diff
    rw [map_mul,map_ofNat,map_sub,map_pow,map_pow,conj_comm hm hx,s.real] at h
    exact mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) (h.trans diff.symm)
  by_contra nz
  have ne : z * conj z ≠ 1 := by
    rw [real,← sq]
    intro one
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (one.trans (one_pow 2).symm) with h|h <;>
      rw [h] at neg <;> norm_num at neg
  obtain ⟨σ,h⟩ := large_squared hm hz nz ne
  have eq (ρ : Aut) : ((‖ρ x‖^2 : ℝ) : ℂ) = ρ x ^2 := by
    rw [norm_sq_cast hm hx,s.real,sq,map_mul]
  have e := congrArg σ diff
  rw [map_mul,map_ofNat,map_sub,map_pow,map_pow,← eq σ,
    show σ (τ x) ^2 = ((‖(τ.trans σ) x‖^2 : ℝ) : ℂ) from (eq (τ.trans σ)).symm,
    ← Complex.ofReal_sub] at e
  have r := congrArg norm e
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at r
  norm_num at r
  have top (ρ : Aut) := pow_le_pow_left₀ (norm_nonneg _) (s.bound ρ) 2
  have le : 4 * ‖σ z‖ ≤ (76/33)^2 := by
    rw [r,abs_le]
    have b : ‖σ (τ x)‖^2 ≤ (76/33)^2 := top (τ.trans σ)
    constructor <;> linarith [top σ,sq_nonneg ‖σ x‖,sq_nonneg ‖σ (τ x)‖]
  nlinarith [norm_nonneg (σ z)]

theorem Small.pure (s : Small x) (hx : x ∈ R 420) :
    x ∈ R 105 ∨ ∃ z ∈ R 105, x = Complex.I*z := by
  have h := Complex.isPrimitiveRoot_I
  have eq (n : ℕ) : Complex.I^(4*n) = 1 := by rw [pow_mul,h.pow_eq_one,one_pow]
  have prim : IsPrimitiveRoot (Complex.I^105) 4 := h.pow_of_coprime _ (by decide)
  obtain ⟨a,ha,e⟩ := expand (by decide : 0 < 105) (by decide : 0 < 4) prim hx
  let y := a 0 - a 2
  let z := a 1 - a 3
  have my : y ∈ R 105 := sub_mem (ha _) (ha _)
  have mz : z ∈ R 105 := sub_mem (ha _) (ha _)
  have form : x = y + Complex.I*z := by
    rw [e,eval,Fin.sum_univ_four]
    simp [y,z,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
    ring
  obtain ⟨τ,move,fix⟩ := power_map (m := 105) (p := 4) (k := 211)
    (by decide) (by decide) (eq 105) (by decide) (by decide)
  have turn : τ Complex.I = -Complex.I := by
    rw [move,show 211 = 4*52+3 by decide,pow_add,eq,one_mul,pow_succ,Complex.I_sq,neg_one_mul]
  have aux : y*(Complex.I*z) ∈ R 420 :=
    mul_mem (ring_mono (by decide : 105 ∣ 420) my)
      (mul_mem (root_mem (eq 105)) (ring_mono (by decide : 105 ∣ 420) mz))
  have zero := s.separate (by decide) hx τ aux (by
    rw [form,map_add,map_mul,fix _ my,fix _ mz,turn]; ring)
    (by rw [map_mul,map_mul,fix _ my,fix _ mz,turn,neg_mul,mul_neg])
  rcases mul_eq_zero.mp zero with z0|z0
  · exact .inr ⟨z,mz,by rw [form,z0,zero_add]⟩
  left
  rwa [form,z0,add_zero]

end CatLib.CyclotomicMean
