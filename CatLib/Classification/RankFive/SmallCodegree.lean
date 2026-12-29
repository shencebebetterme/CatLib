/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:41:26 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectGenerators
public import CatLib.FusionCategory.Codegree.SupportBound

/-! # The smallest formal codegrees in perfect rank five

The first exclusion of Palcoux, *Grothendieck rings of complex fusion
categories, rank 5*, §11, Lemma 11.2, p. 21. The support bound gives
a direct proof for every row, without a hypothesis on the other rows.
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

/-- A row is integral when its simple values are ordinary integers. -/
def isIntegralRow (χ : R) : Prop :=
  ∀ i : I, ∃ a : ℤ, χ (GrothendieckRing.of i.rep) = a

theorem isIntegralRow_of_fixed (χ : R) (fixed : ∀ σ : G, σ.toRingHom.comp χ = χ) :
    isIntegralRow χ := by
  intro i
  obtain ⟨a, ha⟩ := integer_of_fixed_complex (grothendieck_character_isIntegral χ
    (GrothendieckRing.of i.rep)) (fun σ => DFunLike.congr_fun (fixed σ) _)
  exact ⟨a, ha.symm⟩

theorem codegree_nat_of_integral (χ : R) (h : isIntegralRow χ) :
    ∃ f : ℕ, dualCodegree χ = f := by
  choose a ha using h
  refine ⟨∑ i, (a i).natAbs ^ 2, ?_⟩
  have eq := cross_character χ χ
  simp only [ha, map_intCast, ite_true, ← sq] at eq
  rw [← eq, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast, Nat.cast_pow]

namespace SmallRow

theorem support_pairing (χ φ : R) :
    ∑ i ∈ rowSupport χ, φ (GrothendieckRing.of i.rep) * conj (χ (GrothendieckRing.of i.rep)) =
      if φ = χ then dualCodegree φ else 0 := by
  rw [← cross_character]
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  simp only [mem_rowSupport,not_not] at hi
  simp [hi]

theorem support_perron (χ : R) (ne : χ ≠ d) :
    ∑ i ∈ rowSupport χ, χ (GrothendieckRing.of i.rep) * (fusionFPDim ℂ i.rep : ℂ) = 0 := by
  have h := cross_character χ d
  rw [ite_eq_right ne] at h
  have value (i : I) : (d) (GrothendieckRing.of i.rep) = (fusionFPDim ℂ i.rep : ℂ) := by
    rw [RingHom.comp_apply,fusionFPCharacter_of]
    rfl
  simp only [value,Complex.conj_ofReal] at h
  rw [← h]
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  simp only [mem_rowSupport,not_not] at hi
  rw [hi,zero_mul]

theorem nonunit (χ : R) (ne : χ ≠ d) :
    ∃ i ∈ rowSupport χ, i ≠ o := by
  by_contra! h
  have eq := support_perron χ ne
  rw [sum_eq_single_of_mem o (unit_mem_rowSupport χ)
    (fun i hi n => (n (h i hi)).elim),row_unit,
    fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at eq
  norm_num at eq

variable (rank : Fintype.card (SimpleClass C) = 5)
include rank

theorem five : (5 : ℝ) ≤ fusionGlobalFPDim (C := C) ℂ := by
  have h := rank_le_globalFPDim (C := C) ℂ
  simpa [rank] using h

theorem not_perron (χ : R) {n : ℕ} (hn : dualCodegree χ = n) (small : n ≤ 4) :
    χ ≠ d := by
  rintro rfl
  rw [fp_codegree] at hn
  have e : fusionGlobalFPDim (C := C) ℂ = n := by exact_mod_cast hn
  have lt : (n : ℝ) ≤ 4 := by exact_mod_cast small
  linarith [five rank]

end SmallRow

variable (rank : Fintype.card (SimpleClass C) = 5)
include rank
open SmallRow

theorem one_lt_codegree (χ : R) : 1 < (dualCodegree χ).re := by
  by_cases e : χ = d
  · rw [e,fp_codegree,Complex.ofReal_re]
    linarith [five rank]
  obtain ⟨i,hi,ne⟩ := nonunit χ e
  rw [← sum_rowSupport,← add_sum_erase _ _ (unit_mem_rowSupport χ),
    row_unit,Complex.normSq_one]
  apply lt_add_of_pos_right
  exact sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i,mem_erase.mpr ⟨ne,hi⟩,Complex.normSq_pos.mpr ((mem_rowSupport χ i).mp hi)⟩

omit rank [Fintype (SimpleClass C)] in
theorem SmallRow.pair_impossible (perfect : Subsingleton (Skeleton C)ˣ)
    (i : I) (hi : i ≠ o) (a : ℂ) (unit : Complex.normSq a = 1)
    (eq : 1 + a * (fusionFPDim ℂ i.rep : ℂ) = 0) : False := by
  have right : a * (fusionFPDim ℂ i.rep : ℂ) = -1 := by linear_combination eq
  have norm := congrArg Complex.normSq right
  simp [map_mul,unit,Complex.normSq_ofReal] at norm
  nlinarith [perfect_one_lt perfect i hi]

/-- In perfect rank five no character has formal codegree two. -/
theorem no_codegree_two (perfect : Subsingleton (Skeleton C)ˣ)
    (χ : R) (h : dualCodegree χ = 2) : False := by
  have val : dualCodegree χ = ((2 : ℕ) : ℂ) := by simpa
  have ne := not_perron rank χ val (by decide)
  obtain ⟨i,m,n⟩ := nonunit χ ne
  have sub : ({o,i} : Finset I) ⊆ rowSupport χ := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact unit_mem_rowSupport χ
    · exact m
  have two : rowSupport χ = {o,i} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le sub
    simpa [Ne.symm n] using card_support_le_codegree χ val
  have b := normSq_eq_one_of_card χ val (by simp [two,Ne.symm n]) i m
  have eq := support_perron χ ne
  rw [two,sum_insert (by simp [Ne.symm n]),sum_singleton,
    row_unit,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at eq
  exact pair_impossible perfect i n _ b (by simpa using eq)

end CatLib.RankFive
