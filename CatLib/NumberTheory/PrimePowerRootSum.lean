/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:33:16 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection

/-! # Positive integer sums of roots of prime-power order -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicProjection
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

variable {p n : ℕ}

private theorem geom_zero {z : ℂ} {m : ℕ} (h : z^m = 1) (ne : z ≠ 1) :
    ∑ j ∈ Finset.range m, z^j = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [zero_mul,geom_sum_mul,h,sub_self]

/-- Each nonidentity root has nonpositive trace. Sum over the powers
j + p t, with 0 < j < p, repeating each automorphism p times. -/
theorem trace_nonpos (hp : p.Prime) {z : ℂ} (h : z^(p^n) = 1) (ne : z ≠ 1) :
    (∑ j ∈ (Finset.range p).erase 0, ∑ t ∈ Finset.range (p^n), z^(j+p*t)).re ≤ 0 := by
  simp only [pow_add,pow_mul,← Finset.mul_sum,← Finset.sum_mul]
  by_cases e : z ^ p = 1
  · have eq := Finset.sum_erase_add _ (fun j => z^j) (Finset.mem_range.mpr hp.pos)
    rw [geom_zero e ne,pow_zero] at eq
    rw [eq_sub_of_add_eq eq,e]
    simp [-Nat.cast_pow]
  · have t : (z^p)^(p^n) = 1 := by rw [← pow_mul,mul_comm,pow_mul,h,one_pow]
    rw [geom_zero t e,mul_zero]
    simp

/-- A sum of p-power roots equal to a positive integer contains 1. -/
theorem exists_one {ι : Type*} (hp : p.Prime) (s : Finset ι) (z : ι → ℂ)
    (h : ∀ i ∈ s, z i ^ (p^n) = 1) {m : ℕ} (pos : 0 < m) (eq : ∑ i ∈ s, z i = m) :
    ∃ i ∈ s, z i = 1 := by
  by_contra! ne
  let J := (Finset.range p).erase 0
  have fixed (j : ℕ) (hj : j ∈ J) (t : ℕ) :
      ∑ i ∈ s, z i ^ (j+p*t) = (m : ℂ) := by
    obtain ⟨nz,lt⟩ := Finset.mem_erase.mp hj
    have c : (p^n).Coprime (j+p*t) := by
      apply Nat.Coprime.pow_left
      apply hp.coprime_iff_not_dvd.mpr
      intro d
      exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) (Finset.mem_range.mp lt))
        ((Nat.dvd_add_iff_left (dvd_mul_right p t)).mpr d)
    obtain ⟨σ,hσ⟩ := power_automorphism (pow_pos hp.pos _) c
    rw [← map_natCast σ m,← eq,map_sum]
    exact Finset.sum_congr rfl fun i hi => (hσ _ (h i hi)).symm
  have a : (∑ i ∈ s, ∑ j ∈ J, ∑ t ∈ Finset.range (p^n), z i ^ (j+p*t)).re ≤ 0 := by
    rw [Complex.re_sum]
    exact Finset.sum_nonpos fun i hi => trace_nonpos hp (h i hi) (ne i hi)
  rw [Finset.sum_comm] at a
  have b (j) (hj : j ∈ J) : ∑ i ∈ s, ∑ t ∈ Finset.range (p^n), z i ^ (j+p*t) =
      (p^n : ℕ) * (m : ℂ) := by
    rw [Finset.sum_comm]
    simp [fixed j hj]
  rw [Finset.sum_congr rfl b,Finset.sum_const,nsmul_eq_mul] at a
  have jc : 0 < J.card := Finset.card_pos.mpr ⟨1,Finset.mem_erase.mpr
    ⟨one_ne_zero,Finset.mem_range.mpr hp.one_lt⟩⟩
  have pp := hp.pos
  simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    mul_zero,zero_mul,add_zero,sub_zero] at a
  exact (not_lt.mpr a) (by positivity)

end CatLib.CyclotomicProjection
