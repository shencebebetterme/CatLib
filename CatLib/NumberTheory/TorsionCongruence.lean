/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:16:09 +08:00
-/
module

public import CatLib.NumberTheory.TorsionParity
public import Mathlib.Algebra.CharP.Invertible

/-! # Cubing and the phase of a quadratic sum -/

@[expose] public section
noncomputable section
namespace CatLib.TorsionCongruence
open Finset
open scoped Classical
local notation "O" => integralClosure ℤ ℂ

private theorem three_not_unit : ¬ IsUnit ((3:ℕ) : O) := by
  intro e
  have h := integer_dvd_of_algebraic_dvd (by decide : 0 < 3) (m:=1) e.dvd
  norm_num at h

/-- Reduction modulo three times the algebraic integers detects torsion. -/
theorem one (x : O) (hx : IsOfFinOrder x) (h : (3 : O) ∣ x-1) : x = 1 := by
  let n := orderOf x
  have hp : 0 < n := hx.orderOf_pos
  have en : x^n = 1 := pow_orderOf_eq_one _
  by_contra ne
  have e : ∑ i ∈ range n, x^i = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    rw [geom_sum_mul,en,sub_self,zero_mul]
  let J := Ideal.span {((3:ℕ) : O)}
  let q := Ideal.Quotient.mk J
  have eq : q x = 1 := by
    rw [← sub_eq_zero,← map_one q,← map_sub]
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr
    exact Ideal.mem_span_singleton.mpr (by simpa using h)
  have div : (3 : ℤ) ∣ (n:ℤ) := by
    apply integer_dvd_of_algebraic_dvd (by decide : 0 < 3)
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
    simpa [map_sum,eq] using congrArg q e
  let y := x^(n/3)
  have ey : y^3 = 1 := by unfold y; rw [← pow_mul,show n/3*3 = n by omega,en]
  have ny : y ≠ 1 := fun u => (Nat.div_lt_self hp (by decide : 1 < 3)).not_ge
    (orderOf_le_of_pow_eq_one (by omega) u)
  have dy : (3 : O) ∣ y-1 := dvd_trans h
    ⟨∑ i ∈ range (n/3), x^i,by rw [mul_comm,geom_sum_mul]⟩
  obtain ⟨a,ha⟩ := dy
  have t : y^2+y+1 = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ny)
    linear_combination ey
  rw [sub_eq_iff_eq_add.mp ha] at t
  have f : 1 = (3 : O)*(-a-a^2) := by
    apply mul_left_cancel₀ (show (3 : O) ≠ 0 by norm_num)
    linear_combination t
  exact three_not_unit (isUnit_of_dvd_one (by norm_num; exact ⟨_,f⟩))

/-- If cubing permutes the arguments and raises each summand to its
ninth power, a torsion phase with normalization prime to three has
order dividing eight. -/
theorem eighth {G : Type*} [Group G] [Fintype G] (cop : (Nat.card G).Coprime 3)
    (v : G → ℂ) (cube : ∀ i, v (i^3) = v i ^ 9) (int : ∀ i, IsIntegral ℤ (v i))
    {d : ℕ} (hd : ¬ 3 ∣ d) {z : ℂ} (hz : IsOfFinOrder z)
    (s : ∑ i, v i = d * z) : z^8 = 1 := by
  let x : O := ⟨z,TorsionParity.integral hz⟩
  let w (i : G) : O := ⟨_,int i⟩
  have h : ∑ i, w i = d * x := by
    apply Subtype.ext
    change (O).val (∑ i, w i) = (O).val (d*x)
    rw [map_sum,map_mul,map_natCast]
    exact s
  have hx : IsOfFinOrder x := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨orderOf z,hz.orderOf_pos,?_⟩
    apply Subtype.ext
    change (O).val (x ^ orderOf z) = (O).val 1
    rw [map_pow,map_one]
    exact pow_orderOf_eq_one z
  suffices (3 : O) ∣ x^8-1 by
    have e := congrArg (O).val (one _ hx.pow this)
    rw [map_pow,map_one] at e
    exact e
  let J := Ideal.span {((3:ℕ) : O)}
  let : CharP (O ⧸ J) 3 := CharP.quotient O 3 three_not_unit
  let q := Ideal.Quotient.mk J
  have e := congrArg q h
  rw [map_sum,map_mul,map_natCast] at e
  have b : ((d:O ⧸ J)*q x)^9 = (d:O ⧸ J)*q x := by
    rw [← e,show 9 = 3^2 by decide,sum_pow_char_pow]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp (powCoprime cop)
      (fun j => q (w j)))
    rw [← map_pow]
    exact congrArg q (Subtype.ext (cube i).symm)
  have a : (d:O ⧸ J)^9 = d := map_natCast (iterateFrobenius (O ⧸ J) 3 2) d
  rw [mul_pow,a,show 9 = 8+1 by decide,pow_succ] at b
  have u : IsUnit (d:O ⧸ J) := (CharP.isUnit_natCast_iff Nat.prime_three).mpr hd
  have v := (hx.isUnit.map q).mul_left_inj.mp ((u.mul_right_inj.mp b).trans (one_mul _).symm)
  have r : ((3:ℕ) : O) ∣ x^8-1 := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
    rw [map_sub,map_pow,map_one,v,sub_self]
  simpa using r

end CatLib.TorsionCongruence
