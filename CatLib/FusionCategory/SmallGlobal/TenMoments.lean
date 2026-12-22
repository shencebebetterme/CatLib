/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:33:42 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenRadical

/-! # Two moments of orthogonal rows over the golden field -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open QuadraticCharacter
open scoped Classical

theorem golden_moments {ι : Type*} [Fintype ι] (x y : ι → ℂ)
    (coord : ∀ i, IntegerCoordinates 5 (x i) (y i))
    (orth : ∑ i, x i * y i = 0) {n : ℤ} (mass : (n:ℂ) = (∑ i, x i^2) + ∑ i, y i^2) :
    ∑ i, (coord i).trace^2 = n ∧ 5 * ∑ i, (coord i).coeff^2 = n := by
  have half : (∑ i, 2*x i*y i) = 0 := by simp_rw [mul_assoc,← Finset.mul_sum,orth,mul_zero]
  have sq : (Real.sqrt (↑(5:ℕ):ℝ) : ℂ)^2 = 5 := by
    norm_num
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor
  · apply Int.cast_injective (α := ℂ)
    simp only [Int.cast_sum,Int.cast_pow,IntegerCoordinates.sum,add_sq,Finset.sum_add_distrib,half,
      add_zero,mass]
  · apply Int.cast_injective (α := ℂ)
    have e : ∑ i, ((coord i).coeff*(Real.sqrt (↑(5:ℕ):ℝ):ℂ))^2 = n := by
      simp only [← IntegerCoordinates.difference,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        half,sub_zero,mass]
    simp only [mul_pow,sq,← Finset.sum_mul] at e
    simp only [Int.cast_mul,Int.cast_sum,Int.cast_pow,Int.cast_ofNat,mul_comm (5:ℂ)]
    exact e

/-- Four odd traces and the unit alone give the wrong residue modulo
eight. The two orthogonal rows must therefore have at least six entries. -/
theorem golden_rank {ι : Type*} [Fintype ι] (a b : ι → ℤ) (u : ι) (au : a u = 2) (bu : b u = 0)
    (asq : ∑ i, a i^2 = 20) (bsq : ∑ i, b i^2 = 4)
    (par : ∀ i, a i%2 = b i%2)
    (other : ∀ i, b i ≠ 0 → ∃ j, j ≠ i ∧ b j ≠ 0) : 6 ≤ Fintype.card ι := by
  have small (i) : b i^2 = 0 ∨ b i^2 = 1 := by
    by_cases e : b i = 0
    · simp [e]
    obtain ⟨j,ne,z⟩ := other i e
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => b k ^ 2)
      (Finset.subset_univ ({j,i} : Finset ι)) (fun k _ _ => sq_nonneg _)
    rw [Finset.sum_pair ne,bsq] at le
    have := sq_pos_of_ne_zero z
    right
    have w : -1 ≤ b i ∧ b i ≤ 1 := by constructor <;> nlinarith
    rcases (show b i = 1 ∨ b i = -1 by omega) with h|h <;> rw [h] <;> decide
  let s := Finset.univ.erase u
  have bsum : ∑ i ∈ s, b i^2 = 4 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),bsq,bu];norm_num
  have asum : ∑ i ∈ s, a i^2 = 16 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),asq,au];norm_num
  have ne : ∃ i ∈ s, b i^2 = 0 := by
    by_contra! h
    have div : 8 ∣ (∑ i ∈ s, (a i^2 - b i^2)) := by
      apply Finset.dvd_sum
      intro i hi
      have eq := (small i).resolve_left (h i hi)
      have odd := par i
      have e : a i%2 = 1 := by rcases sq_eq_one_iff.mp eq with e|e <;> omega
      rw [eq,Int.dvd_iff_emod_eq_zero,Int.sub_emod,pow_two,Int.mul_emod]
      have lo : 0 ≤ a i%8 := by omega
      have up : a i%8 < 8 := by omega
      rcases (show a i%8=1 ∨ a i%8=3 ∨ a i%8=5 ∨ a i%8=7 by omega) with h₁|h₁|h₁|h₁ <;>
        rw [h₁] <;> decide
    rw [Finset.sum_sub_distrib,asum,bsum] at div
    contradiction
  obtain ⟨i,hi,h⟩ := ne
  have bound := Finset.sum_le_sum (s := s.erase i) (f := fun j => b j^2) (g := fun _ => (1:ℤ))
    fun j _ => by have := small j;omega
  rw [Finset.sum_erase_eq_sub hi,bsum,h,Finset.sum_const,Finset.card_erase_of_mem hi,
    Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,nsmul_eq_mul] at bound
  omega

end CatLib.SmallGlobal
