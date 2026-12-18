/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:44:48 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Pair

/-! # Recovering a sparse Fourier expansion from the nontrivial translates -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {p : ℕ} {s : Finset (Fin p)} {u b : Fin p → ℂ}

def wave (s : Finset (Fin p)) (u b : Fin p → ℂ) (k : ℕ) :=
  ∑ i ∈ s, u i ^k * b i

def coeffAt (s : Finset (Fin p)) (u b : Fin p → ℂ) (w : ℂ) :=
  ∑ i ∈ s, if u i = w then b i else 0

theorem extract (pos : 0 < p) (root : ∀ i, u i ^ p = 1) {w : ℂ} (hw : w^p = 1) :
    ∑ k ∈ range p, wave s u b k / w^k = p * coeffAt s u b w := by
  have nz : w ≠ 0 := by intro e; rw [e,zero_pow pos.ne'] at hw; exact zero_ne_one hw
  simp only [wave,coeffAt,sum_div,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  split
  · rename_i h
    simp [h,nz]
  rename_i ne
  have h : ∑ k ∈ range p, (u i / w)^k = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show u i / w ≠ 1 from
      fun e => ne ((div_eq_one_iff_eq nz).mp e)))
    rw [geom_sum_mul,div_pow,root,hw,div_one,sub_self,zero_mul]
  simp_rw [mul_div_right_comm,← div_pow]
  rw [← sum_mul,h,zero_mul,mul_zero]

theorem coeff_missing (w : ℂ) (h : w ∉ s.image u) : coeffAt s u b w = 0 :=
  sum_eq_zero fun i hi => ite_eq_right (fun e => h (mem_image.mpr ⟨i,hi,e⟩))

theorem coeff_self (inj : Function.Injective u) {i : Fin p} (hi : i ∈ s) :
    coeffAt s u b (u i) = b i := by simp [coeffAt,inj.eq_iff,hi]

theorem real_defect (pos : 0 < p) (root : ∀ i, u i ^ p = 1)
    (real : ∀ k < p, (10 ≤ p → k ≠ 0) → conj (wave s u b k) = wave s u b k) :
    ∀ v : ℂ, v^p = 1 →
      (p:ℂ) * coeffAt s (conj ∘ u) (conj ∘ b) v - p * coeffAt s u b v =
        conj (wave s u b 0) - wave s u b 0 := by
  have rc (i) : (conj ∘ u) i ^ p = 1 := by simp only [Function.comp_apply,← map_pow,root,map_one]
  have e (v : ℂ) (hv : v^p = 1) :
      (p:ℂ) * coeffAt s (conj ∘ u) (conj ∘ b) v - p * coeffAt s u b v =
        conj (wave s u b 0) - wave s u b 0 := by
    rw [← extract pos root hv,← extract pos rc hv,← sum_sub_distrib,
      sum_eq_single_of_mem 0 (mem_range.mpr pos)]
    · simp [wave]
    · intro k hk ne
      have r := real k (mem_range.mp hk) (fun _ => ne)
      simp only [wave,map_sum,map_mul,map_pow] at r
      exact sub_eq_zero.mpr (congrArg (· / v^k) r)
  exact e

/-- Reality on the nonidentity translates suffices when the combined supports
of a wave and its conjugate miss a frequency. -/
theorem real_coeff (pos : 0 < p) (root : ∀ i, u i ^ p = 1) (inj : Function.Injective u)
    (real : ∀ k < p, (10 ≤ p → k ≠ 0) → conj (wave s u b k) = wave s u b k)
    (sparse : 10 ≤ p → 2 * s.card < p) {w : ℂ} (hw : w^p = 1) :
    coeffAt s (conj ∘ u) (conj ∘ b) w = coeffAt s u b w := by
  have e := real_defect pos root real
  have r : conj (wave s u b 0) - wave s u b 0 = 0 := by
    by_cases big : 10 ≤ p
    · obtain ⟨v,hv,miss⟩ := exists_mem_notMem_of_card_lt_card
        (s := s.image u ∪ s.image (conj ∘ u)) (t := univ.image u) (by
          rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
          exact (card_union_le _ _).trans_lt ((add_le_add card_image_le card_image_le).trans_lt
            (by simpa [two_mul] using sparse big)))
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      rw [mem_union,not_or] at miss
      rw [← e _ (root i),coeff_missing _ miss.1,coeff_missing _ miss.2,mul_zero,sub_self]
    · exact sub_eq_zero.mpr (real 0 pos (fun l => (big l).elim))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne') (sub_eq_zero.mp ((e w hw).trans r))

theorem partner_of_coeff (inj : Function.Injective u) {i : Fin p} (hi : i ∈ s) (ne : b i ≠ 0)
    (e : coeffAt s (conj ∘ u) (conj ∘ b) (u i) = coeffAt s u b (u i)) :
    ∃ j ∈ s, u j = conj (u i) ∧ b j = conj (b i) := by
  rw [coeff_self inj hi] at e
  have h : u i ∈ s.image (conj ∘ u) := by
    by_contra miss
    rw [coeff_missing _ miss] at e
    exact ne e.symm
  obtain ⟨j,hj,h⟩ := mem_image.mp h
  have ci : Function.Injective (conj ∘ u) := Complex.conjAe.injective.comp inj
  rw [← h,coeff_self ci hj] at e
  exact ⟨j,hj,by rw [← h]; simp,by rw [← e]; simp⟩

theorem partner (pos : 0 < p) (root : ∀ i, u i ^ p = 1) (inj : Function.Injective u)
    (real : ∀ k < p, (10 ≤ p → k ≠ 0) → conj (wave s u b k) = wave s u b k)
    (sparse : 10 ≤ p → 2 * s.card < p) {i : Fin p} (hi : i ∈ s) (ne : b i ≠ 0) :
    ∃ j ∈ s, u j = conj (u i) ∧ b j = conj (b i) := by
  have e := real_coeff pos root inj real sparse (root i)
  exact partner_of_coeff inj hi ne e

end CatLib.CyclotomicMean
