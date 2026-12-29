/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:45:25 +08:00
-/
module

public import CatLib.Classification.RankFive.FourColumns

/-! # Integral rows of codegree four

Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§11, Lemma 11.2 (p. 21). In the nonunit columns the two integral
rows each have squared length three and mutual pairing minus one.
They agree up to sign on a nonzero column. Their sum then vanishes
in all other nonunit columns, contradicting perfectness.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector Codegree InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
open Finset

namespace SmallRow

private theorem signed {α : Type*} [DecidableEq α] (s : Finset α) (h : s.card = 4)
    (x y : α → ℤ) (hx : ∑ i ∈ s, x i ^ 2 = 3) (hy : ∑ i ∈ s, y i ^ 2 = 3)
    (hs : ∑ i ∈ s, x i * y i = -1) :
    ∃ i ∈ s, ((x i + y i) = 2 ∨ x i + y i = -2) ∧
      ∀ j ∈ s, j ≠ i → x j + y j = 0 := by
  have pos : ∃ i ∈ s, 1 < x i ^ 2 + y i ^ 2 + x i * y i := by
    by_contra! le
    have low := sum_le_sum le
    rw [sum_add_distrib,sum_add_distrib,hx,hy,hs,sum_const,h] at low
    norm_num at low
  obtain ⟨i,hi,lt⟩ := pos
  have a := (single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) hi).trans_eq hx
  have b := (single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) hi).trans_eq hy
  have vals (z : ℤ) (bound : z ^ 2 ≤ 3) : z = -1 ∨ z = 0 ∨ z = 1 := by
    have lo : -1 ≤ z := by by_contra! e; nlinarith
    have hi : z ≤ 1 := by by_contra! e; nlinarith
    omega
  have good : x i + y i = 2 ∨ x i + y i = -2 := by
    rcases vals _ a with u | u | u <;> rcases vals _ b with v | v | v <;>
      norm_num [u,v] at lt <;> omega
  have total : ∑ j ∈ s, (x j + y j)^2 = 4 := by
    simp_rw [show ∀ j, (x j + y j)^2 = x j^2 + y j^2 + 2 * (x j * y j) from fun j => by ring]
    rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,hx,hy,hs]
    norm_num
  rw [← add_sum_erase _ _ hi] at total
  have zero : ∑ j ∈ s.erase i, (x j + y j)^2 = 0 := by
    rcases good with e | e <;> rw [e] at total <;> linarith
  refine ⟨i,hi,good,?_⟩
  intro j hj nj
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    zero j (mem_erase.mpr ⟨nj,hj⟩))

private theorem integral_pairing (χ ψ : R) (x y : I → ℤ)
    (hx : ∀ i : I, χ (GrothendieckRing.of i.rep) = x i)
    (hy : ∀ i : I, ψ (GrothendieckRing.of i.rep) = y i)
    (val : dualCodegree χ = 4) :
    ∑ i ∈ univ.erase o, x i * y i = (if χ = ψ then 3 else -1) := by
  have h := cross_character χ ψ
  rw [← add_sum_erase _ _ (mem_univ o),row_unit,row_unit,val] at h
  simp only [hx,hy,map_one,one_mul,map_intCast,← Int.cast_mul,← Int.cast_sum] at h
  split_ifs at h ⊢ <;> norm_cast at h <;> linarith

private theorem linear_relation (χ : R) (ne : χ ≠ d)
    (x : I → ℤ) (hx : ∀ i : I, χ (GrothendieckRing.of i.rep) = x i) :
    ∑ i ∈ univ.erase o, (x i : ℂ) * (fusionFPDim ℂ i.rep : ℂ) = -1 := by
  have h := support_perron χ ne
  rw [sum_subset (subset_univ _) (fun i _ n => by
    simp only [mem_rowSupport,not_not] at n
    rw [n,zero_mul]),← add_sum_erase _ _ (mem_univ o),row_unit,
    fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Complex.ofReal_one,one_mul] at h
  simp only [hx] at h
  linear_combination h

end SmallRow

open SmallRow

/-- Two distinct integral rows of codegree four cannot coexist. -/
theorem no_two_four
    (rank : Fintype.card (SimpleClass C) = 5)
    (perfect : Subsingleton (Skeleton C)ˣ)
    (χ ψ : R) (ne : χ ≠ ψ) (hi : isIntegralRow χ) (hj : isIntegralRow ψ)
    (h : dualCodegree χ = 4) (g : dualCodegree ψ = 4) : False := by
  choose x hx using hi
  choose y hy using hj
  have card : (univ.erase o).card = 4 := by simp [card_erase_of_mem,rank]
  obtain ⟨i,mem,sign,rest⟩ := signed _ card x y
    (by simpa only [sq,ite_true] using integral_pairing χ χ x x hx hx h)
    (by simpa only [sq,ite_true] using integral_pairing ψ ψ y y hy hy g)
    (by simpa only [ite_eq_right ne] using integral_pairing χ ψ x y hx hy h)
  have a := linear_relation χ (not_perron rank χ (n := 4) (by simpa) (by decide)) x hx
  have b := linear_relation ψ (not_perron rank ψ (n := 4) (by simpa) (by decide)) y hy
  have eq := congrArg₂ (· + ·) a b
  rw [← sum_add_distrib] at eq
  simp only [← add_mul,← Int.cast_add] at eq
  rw [sum_eq_single_of_mem i mem (fun j hj nj => by simp [rest j hj nj])] at eq
  have gt := perfect_one_lt perfect i (mem_erase.mp mem).1
  rcases sign with pos | neg
  · rw [pos] at eq
    norm_num at eq
    have e : fusionFPDim ℂ i.rep = -1 := by
      apply Complex.ofReal_injective
      push_cast
      linear_combination eq / 2
    linarith
  · rw [neg] at eq
    norm_num at eq
    linarith

end CatLib.RankFive
