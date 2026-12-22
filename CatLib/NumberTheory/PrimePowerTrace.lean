/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:41:34 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicIntegerNorm
public import Mathlib.Algebra.CharP.Quotient

/-! # Divisibility of orbit sums in prime-power cyclotomic fields -/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial IntermediateField
open scoped IntermediateField Classical
local notation "O" => integralClosure ℤ ℂ

theorem integer_dvd_of_algebraic_dvd {p : ℕ} (pos : 0 < p) {m : ℤ}
    (div : (p : O) ∣ (m : O)) : (p:ℤ) ∣ m := by
  obtain ⟨c,hc⟩ := div
  have eq := congrArg (integralClosure ℤ ℂ).val hc
  rw [map_intCast,map_mul,map_natCast] at eq
  have rat : IsIntegral ℤ ((m:ℚ) / p) := by
    apply (isIntegral_ratCast_iff (K := ℂ)).mp
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,eq,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne' : (p:ℂ) ≠ 0)]
    exact c.property
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  refine ⟨a,?_⟩
  change (a:ℚ) = (m:ℚ) / p at ha
  rw [eq_div_iff (by positivity)] at ha
  rw [mul_comm]
  exact_mod_cast ha.symm

/-- The first two power sums of algebraic integers agree modulo two
whenever both are rational integers. -/
theorem even_square_sum_of_zero {I : Type*} [Fintype I] (v : I → ℂ)
    (int : ∀ i, IsIntegral ℤ (v i)) (z : ∑ i, v i = 0)
    {m : ℤ} (sq : ∑ i, v i ^ 2 = (m:ℂ)) : (2:ℤ) ∣ m := by
  let w (i : I) : O := ⟨_,int i⟩
  have a : ∑ i, w i = 0 := by
    apply Subtype.ext
    change (O).val _ = (O).val 0
    rw [map_sum,map_zero]
    exact z
  have b : ∑ i, w i ^ 2 = (m:O) := by
    apply Subtype.ext
    change (O).val _ = (O).val (m:O)
    simp only [map_sum,map_pow,map_intCast]
    exact sq
  apply integer_dvd_of_algebraic_dvd (by decide : 0 < 2)
  by_cases h : IsUnit ((2:ℕ) : O)
  · exact h.dvd
  let J := Ideal.span {((2:ℕ) : O)}
  let : CharP (O ⧸ J) 2 := CharP.quotient O 2 h
  let q := Ideal.Quotient.mk J
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  have e := congrArg (frobenius (O ⧸ J) 2) (congrArg q a)
  rw [map_zero,map_zero,map_sum,map_sum] at e
  rw [← b,map_sum]
  simpa only [map_pow] using! e

/-- In characteristic p the iterated Frobenius sends all conjugates of
a p-power root of unity to one. Thus a sum of a multiple of p conjugates
of a cyclotomic integer, when rational integral, is a multiple of p. -/
theorem prime_power_sum_dvd {p n : ℕ} (hp : p.Prime) {ζ x : ℂ}
    (root : IsPrimitiveRoot ζ (p^n)) (mem : x ∈ ℚ⟮ζ⟯) (int : IsIntegral ℤ x)
    {I : Type*} [Fintype I] (σ : I → ℂ ≃ₐ[ℚ] ℂ) (dv : p ∣ Fintype.card I)
    {m : ℤ} (sum : ∑ i, σ i x = m) : (p:ℤ) ∣ m := by
  have pos := hp.pos
  let : Fact p.Prime := ⟨hp⟩
  have ha := (mem_cyclotomicRing_iff_isIntegral root mem).mpr int
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨f,rfl⟩ := ha
  let z (i : I) : O := ⟨σ i ζ, (root.isIntegral (by positivity)).map
    (σ i).toRingHom.toIntAlgHom⟩
  have e : ∑ i, aeval (z i) f = (m : O) := by
    apply Subtype.ext
    change (integralClosure ℤ ℂ).val _ = (integralClosure ℤ ℂ).val (m : O)
    rw [map_sum,map_intCast,← sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← aeval_algHom_apply (integralClosure ℤ ℂ).val]
    exact aeval_algHom_apply (σ i).toRingHom.toIntAlgHom ζ f
  have div : (p : O) ∣ (m : O) := by
    by_cases h : IsUnit (p : O)
    · exact h.dvd
    let J := Ideal.span {(p : O)}
    let : CharP (O ⧸ J) p := CharP.quotient O p h
    let g := ((iterateFrobenius (O ⧸ J) p n).comp (Ideal.Quotient.mk J)).toIntAlgHom
    have gz (i) : g (z i) = 1 := by
      change Ideal.Quotient.mk J (z i) ^ (p^n) = 1
      have pow : z i ^ (p^n) = 1 := Subtype.ext (by
        change (σ i ζ) ^ (p^n) = 1
        rw [← map_pow,root.pow_eq_one,map_one])
      rw [← map_pow,pow,map_one]
    have gf (i) : g (aeval (z i) f) = aeval (1 : O ⧸ J) f :=
      (aeval_algHom_apply g (z i) f).symm.trans (by rw [gz]; rfl)
    have eq := congrArg g e
    simp only [map_sum,gf,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,map_intCast,(CharP.cast_eq_zero_iff (O ⧸ J) p _).mpr dv,zero_mul] at eq
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    rw [map_intCast,← eq]
  exact integer_dvd_of_algebraic_dvd pos div

end CatLib
