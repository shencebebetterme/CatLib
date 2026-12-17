/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.FifthOrder

/-! # Fourier inversion of the middle twists

The first γ² moment and the first γ-indicator imply two homogeneous
relations on four sums of fifth roots. Their coefficients are rational
after cancelling a common radical, so all four nonzero Fourier
coefficients satisfy the same relations.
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

namespace Modal
variable {L : Type*} [Fintype L] (d : Modal L)

theorem gamma_first : ∑ i, d.q i * (d.gamma i : ℂ) * d.t i = 1 := by
  simp only [Data.gamma,Data.m,Data.v,Data.z,Data.h,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat,mul_sub,mul_add,sub_mul,add_mul,
    mul_left_comm (d.q _) (3 : ℂ),mul_assoc (3 : ℂ),Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,d.first]
  norm_num

theorem middle_sum : d.phase 6 1 + d.phase 7 1 + d.phase 8 1 + d.phase 9 1 = 0 := by
  have e := d.expand_phase (fun k => (K.c k : ℂ) * K.c k) 1
  simp only [pow_one,← d.kc,d.gamma_twist] at e
  norm_num [K.c,K.p,K.v,K.z,K.h] at e
  linear_combination -e

theorem middle_diff :
    d.phase 6 1 - d.phase 7 1 + 3 * (d.phase 8 1 - d.phase 9 1) = 0 := by
  have e := d.expand_phase (fun k => Q k * K.c k) 1
  simp only [pow_one,← d.q_kind,← d.kc,d.gamma_first] at e
  have hne : 2 * (φ : ℂ) - 1 ≠ 0 := by
    have v : 2 * φ - 1 ≠ 0 := by linarith [Real.one_lt_goldenRatio]
    exact_mod_cast v
  apply mul_left_cancel₀ hne
  unfold Q at e
  generalize (φ : ℂ) = z at e ⊢
  norm_num [K.x,K.y,K.b,K.c,K.p,K.h,K.v,K.z] at e
  linear_combination -30 * e + 3 * d.middle_sum

theorem phase_rel (n : ℕ) (hn : 0 < n) (lt : n < 5) :
    d.phase 6 n + d.phase 7 n + d.phase 8 n + d.phase 9 n = 0 ∧
    d.phase 6 n - d.phase 7 n + 3 * (d.phase 8 n - d.phase 9 n) = 0 := by
  have h : Nat.Coprime 5 n := by interval_cases n <;> decide
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism (by decide) h
  have s (k : Kind) (hk : Middle k) : σ (d.phase k 1) = d.phase k n := by
    rw [phase,map_sum,phase]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_one,hσ _ (d.fifth (i := i) (by rw [(d.fiber_iff _ _).mp hi]; exact hk))]
  have a := s 6 (by unfold Middle; decide)
  have b := s 7 (by unfold Middle; decide)
  have c := s 8 (by unfold Middle; decide)
  have e := s 9 (by unfold Middle; decide)
  constructor
  · simpa only [map_add,a,b,c,e,map_zero] using congrArg σ d.middle_sum
  simpa only [map_add,map_sub,map_mul,map_ofNat,a,b,c,e,map_zero] using congrArg σ d.middle_diff

private theorem indicator_five (v x : ℂ) (hv : v^5 = 1) (hx : x^5 = 1) :
    ∑ n ∈ Finset.range 5, v^n * (x⁻¹)^n = if v = x then 5 else 0 := by
  have nz : x ≠ 0 := by intro h; simp [h] at hx
  simp only [← mul_pow]
  by_cases e : v = x
  · simp [e,mul_inv_cancel₀ nz]
  rw [ite_eq_right e]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (show v * x⁻¹ ≠ 1 from fun h => e
    ((div_eq_one_iff_eq nz).mp (by rw [div_eq_mul_inv]; exact h))))
  rw [geom_sum_mul,mul_pow,hv,inv_pow,hx,inv_one,one_mul,sub_self,zero_mul]

def num (k : Kind) (x : ℂ) := ((d.fiber k).filter (fun i => d.t i = x)).card

theorem invert (k : Kind) (hk : Middle k) (x : ℂ) (hx : x^5 = 1) :
    ∑ n ∈ Finset.range 5, d.phase k n * (x⁻¹)^n = (d.num k x : ℂ) * 5 := by
  simp only [phase,Finset.sum_mul]
  rw [Finset.sum_comm]
  have v (i) (hi : i ∈ d.fiber k) := indicator_five (d.t i) x
    (d.fifth (i := i) (by rw [(d.fiber_iff _ _).mp hi]; exact hk)) hx
  rw [Finset.sum_congr rfl v,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem pairs (x : ℂ) (hx : x^5 = 1) :
    d.num 6 x = d.num 7 x ∧ d.num 8 x = d.num 9 x ∧ d.num 6 x + d.num 8 x = 1 := by
  let P (k : Kind) (n : ℕ) := d.phase k n * (x⁻¹)^n
  have v (k) : P k 0 = (d.count k : ℂ) := by simp [P,phase,count]
  obtain ⟨a,b,c,e⟩ := d.counts
  have steps (n) (hn : n ∈ Finset.range 5) :
      P 6 n + P 7 n + P 8 n + P 9 n = (if n = 0 then 10 else 0) ∧
      P 6 n - P 7 n + 3 * (P 8 n - P 9 n) = 0 := by
    by_cases zero : n = 0
    · rw [zero]; norm_num [v,a,b,c,e]
    obtain ⟨u,w⟩ := d.phase_rel n (Nat.pos_of_ne_zero zero) (Finset.mem_range.mp hn)
    rw [ite_eq_right zero]
    unfold P
    constructor
    · linear_combination (x⁻¹)^n * u
    linear_combination (x⁻¹)^n * w
  have s := Finset.sum_congr rfl (fun n hn => (steps n hn).1)
  have t := Finset.sum_congr rfl (fun n hn => (steps n hn).2)
  have h (k) (hk : Middle k) : ∑ n ∈ Finset.range 5, P k n = (d.num k x : ℂ) * 5 :=
    d.invert k hk x hx
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    h 6 (by unfold Middle; decide),h 7 (by unfold Middle; decide),
    h 8 (by unfold Middle; decide),h 9 (by unfold Middle; decide),
    Finset.sum_ite_eq',Finset.mem_range,Finset.sum_const_zero] at s t
  have u : d.num 6 x + d.num 7 x + d.num 8 x + d.num 9 x = 2 := by
    have h : (d.num 6 x : ℂ) + d.num 7 x + d.num 8 x + d.num 9 x = 2 := by
      rw [ite_eq_left (by decide)] at s
      linear_combination s/5
    exact_mod_cast h
  have w : (d.num 6 x : ℤ) - d.num 7 x + 3 * ((d.num 8 x : ℤ) - d.num 9 x) = 0 := by
    have h : (d.num 6 x : ℂ) - d.num 7 x + 3 * ((d.num 8 x : ℂ) - d.num 9 x) = 0 := by
      linear_combination t/5
    exact_mod_cast h
  omega

end Modal
end Palcoux
end CatLib.MoritaClassification
