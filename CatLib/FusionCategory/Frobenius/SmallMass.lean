/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:00:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallSpectrum
public import CatLib.NumberTheory.DNumberIdeal

/-! # Sums of small masses and equality of their ideals -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open scoped Classical
set_option maxHeartbeats 850000

private theorem odd_power {n : ℕ} (hn : 0 < n) {z w : ℂ}
    (h : IsPrimitiveRoot z n) (g : IsPrimitiveRoot w n) : ∃ a : ℕ, Odd a ∧ z^a = w := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,_,e⟩ := h.eq_pow_of_pow_eq_one g.pow_eq_one
  by_cases o : Odd a
  · exact ⟨a,o,e⟩
  have cp := (h.pow_iff_coprime hn a).mp (e.symm ▸ g)
  have odd : Odd n := by
    by_contra bad
    have := cp.gcd_eq_one
    rw [Nat.odd_iff] at o bad
    have two : 2 ∣ a.gcd n := Nat.dvd_gcd (by omega) (by omega)
    omega
  exact ⟨a+n,by rw [Nat.odd_iff] at o odd ⊢; omega,by rw [pow_add,h.pow_eq_one,mul_one,e]⟩

private theorem ratio {n : ℕ} (hn : 0 < n) {z : ℂ} (h : IsPrimitiveRoot z n)
    (σ : ℂ ≃ₐ[ℚ] ℂ) : IsIntegral ℤ ((1+z) / (1+σ z)) := by
  have g := h.map_of_injective σ.injective
  obtain ⟨a,ha,e⟩ := odd_power hn g h
  by_cases zero : 1 + σ z = 0
  · rw [zero,div_zero]; exact isIntegral_zero
  have eq : (1+z) / (1+σ z) = ∑ i ∈ Finset.range a, (-σ z)^i := by
    rw [div_eq_iff zero]
    have geom := geom_sum_mul (-σ z) a
    rw [ha.neg_pow,e] at geom
    linear_combination geom
  rw [eq]
  exact IsIntegral.sum _ fun i _ => (g.isIntegral hn).neg.pow i

theorem IndexSpectrum.small_dNumber {q : ℝ} (h : IndexSpectrum q) (le : q ≤ 4) :
    IsDNumber (q : ℂ) := by
  apply (isDNumber_iff_integral_ratios ((isIntegral_algebraMap_iff
    (R := ℤ) (A := ℝ)).mpr h.integral)).mpr
  intro σ
  change IsIntegral ℤ ((q : ℂ) / σ (q : ℂ))
  rcases le.eq_or_lt with eq | lt
  · rw [eq]
    norm_num [map_ofNat]
    exact isIntegral_one
  obtain ⟨n,hn,val⟩ := h.jones lt
  have pos : 0 < n := by omega
  let θ := 2 * (Real.pi / n)
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : IsPrimitiveRoot z n := by
    convert Complex.isPrimitiveRoot_exp n pos.ne' using 1
    unfold z θ
    push_cast
    ring_nf
  have eq : (q : ℂ) = (1+z) * (1+z⁻¹) := by
    have e : q = 2 + 2 * Real.cos θ := by
      unfold θ
      rw [Real.cos_two_mul]
      linarith
    have zn := hz.ne_zero pos.ne'
    rw [e,show (1+z)*(1+z⁻¹) = 2 + z + z⁻¹ by field_simp; ring]
    unfold z
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg,Complex.sin_neg]
    ring
  rw [eq,map_mul,map_add,map_add,map_one,← div_mul_div_comm]
  exact (ratio pos hz σ).mul (ratio pos hz.inv σ)

theorem IndexSpectrum.le_two {q : ℝ} (h : IndexSpectrum q) (le : q ≤ 2) :
    q = 1 ∨ q = 2 := h.gap.imp_right (fun a => le_antisymm le a)

/-- Conjugacy and equality of principal ideals in the ring of all algebraic integers. -/
structure MassAgreement (c : ℂ) (q : ℝ) : Prop where
  conjugate : ConjugateMass c q
  integral : IsIntegral ℤ c
  fpIntegral : IsIntegral ℤ (q : ℂ)
  ideal : algebraicIntegerIdeal c integral = algebraicIntegerIdeal (q : ℂ) fpIntegral

theorem ConjugateMass.agreement {q : ℝ} {c : ℂ} (h : ConjugateMass c q)
    (spec : IndexSpectrum q) (small : q ≤ 4) : MassAgreement c q := by
  obtain ⟨σ,e⟩ := h
  obtain ⟨i,d⟩ := spec.small_dNumber small
  have a : σ.symm (q : ℂ) = c := σ.symm_apply_eq.mpr e.symm
  subst c
  exact ⟨⟨σ,e⟩,i.map (σ.symm.toAlgHom.restrictScalars ℤ),i,(d σ.symm).symm⟩

theorem ConjugateMass.add {q r : ℝ} {c d : ℂ} (h : ConjugateMass c q)
    (k : ConjugateMass d r) (f : IndexSpectrum q) (g : IndexSpectrum r) (le : q+r ≤ 4) :
    ConjugateMass (c+d) (q+r) := by
  obtain ⟨σ,a⟩ := h
  obtain ⟨τ,b⟩ := k
  by_cases s : q ≤ 2
  · refine ⟨τ,?_⟩
    rw [map_add,b,Complex.ofReal_add]
    have e : τ c = (q : ℂ) := by
      rw [← σ.symm_apply_apply c,a]
      rcases f.le_two s with e|e <;> simp [e,map_ofNat]
    rw [e]
  refine ⟨σ,?_⟩
  rw [map_add,a,Complex.ofReal_add]
  have e : σ d = (r : ℂ) := by
    rw [← τ.symm_apply_apply d,b]
    rcases g.le_two (by linarith) with e|e <;> simp [e,map_ofNat]
  rw [e]

theorem small_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ι → ℂ) (q : ι → ℝ)
    (spec : ∀ i ∈ s, IndexSpectrum (q i))
    (one : ∀ i ∈ s, q i ≤ 4 → ConjugateMass (c i) (q i)) (small : ∑ i ∈ s, q i ≤ 4) :
    MassAgreement (∑ i ∈ s, c i) (∑ i ∈ s, q i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp only [Finset.sum_singleton] at *; exact (one i (by simp) small).agreement (spec i (by simp)) small
  | cons i s hi hs ih =>
    rw [Finset.sum_cons] at small
    rw [Finset.sum_cons,Finset.sum_cons]
    have f := spec i (by simp)
    have g := IndexSpectrum.sum hs (f := q) (fun j hj => spec j (by simp [hj]))
    have t := ih (fun j hj => spec j (by simp [hj])) (fun j hj => one j (by simp [hj]))
      (by linarith [f.pos])
    exact ((one i (by simp) (by linarith [g.pos])).add t.conjugate f g small).agreement (f.add g) small

end CatLib.Frobenius
