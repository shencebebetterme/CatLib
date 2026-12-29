/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:43:45 +08:00
-/
module

public import CatLib.Classification.RankFive.SparseRows

/-! # A character supported at four places

A formal codegree of four and support of size four force all supported
values to have absolute value one. If one of them is nonreal, it belongs
to a dual pair. Orthogonality to the conjugate character makes that pair
purely imaginary, leaving an impossible two-term Perron relation.

This completes the small-codegree integrality step in Palcoux,
*Grothendieck rings of complex fusion categories, rank 5*, §11,
Lemma 11.2 (p. 21), also when three rows share the codegree.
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
local notation "δ" => fusionDualClass (C := C) ℂ

theorem dual_value (χ : R) (i : I) :
    χ (GrothendieckRing.of (δ i).rep) = conj (χ (GrothendieckRing.of i.rep)) := by
  rw [GrothendieckRing.of_iso (fusionDualClassRepIso ℂ i)]
  exact character_dual_eq_conjugate χ i

private theorem square_zero (χ : R) (i : I)
    (ne : conj (χ (GrothendieckRing.of i.rep)) ≠ χ (GrothendieckRing.of i.rep)) :
    ∑ j ∈ rowSupport χ, χ (GrothendieckRing.of j.rep) ^ 2 = 0 := by
  let ψ := (starRingEnd ℂ).comp χ
  have diff : ψ ≠ χ := fun e => ne (DFunLike.congr_fun e _)
  have eq := support_pairing χ ψ
  rw [ite_eq_right diff] at eq
  simpa [ψ,sq] using congrArg (starRingEnd ℂ) eq

private theorem split_four {α : Type*} [DecidableEq α] {s : Finset α} {a b c : α}
    (n : s.card = 4) (p : a ∈ s) (q : b ∈ s) (r : c ∈ s)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ w ∈ s, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ s = {a,b,c,w} := by
  obtain ⟨w,hw,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Finset α).card < s.card by simp [Ne.symm ba,Ne.symm ca,Ne.symm cb,n])
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨wa,wb,wc⟩ := out
  refine ⟨w,hw,wa,wb,wc,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  · simp [Ne.symm ba,Ne.symm ca,Ne.symm cb,Ne.symm wa,Ne.symm wb,Ne.symm wc,n]

private theorem real_square {a : ℂ} (unit : Complex.normSq a = 1) (real : conj a = a) :
    a ^ 2 = 1 := by
  rw [sq]
  simpa only [real,unit,Complex.ofReal_one] using Complex.mul_conj a

private theorem real_of_four (perfect : Subsingleton (Skeleton C)ˣ)
    (χ : R) (ne : χ ≠ d) (val : dualCodegree χ = ((4 : ℕ) : ℂ))
    (size : (rowSupport χ).card = 4) (i : I) (hi : i ∈ rowSupport χ) :
    conj (χ (GrothendieckRing.of i.rep)) = χ (GrothendieckRing.of i.rep) := by
  by_contra nonreal
  have stable (j : I) (hj : j ∈ rowSupport χ) : δ j ∈ rowSupport χ := by
    rw [mem_rowSupport,dual_value]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr ((mem_rowSupport _ _).mp hj)
  have ni : i ≠ o := by rintro rfl; simp [row_unit] at nonreal
  have nd : δ i ≠ o := by
    intro h
    apply ni
    simpa [fusionDualClass_involutive ℂ i,fusionDualClass_unit] using congrArg (δ) h
  have di : δ i ≠ i := fun h => nonreal ((dual_value χ i).symm.trans (by rw [h]))
  obtain ⟨w,hw,nw,wi,wd,hs⟩ :=
    split_four size (unit_mem_rowSupport χ) hi (stable i hi) ni nd di
  have self : δ w = w := by
    have h := stable w hw
    rw [hs] at h
    simp only [mem_insert,mem_singleton] at h
    have inv := fusionDualClass_involutive (C := C) ℂ
    rcases h with h | h | h | h
    · exact (nw (inv.injective (h.trans (fusionDualClass_unit ℂ).symm))).elim
    · exact (wd (inv.injective (h.trans (inv i).symm))).elim
    · exact (wi (inv.injective h)).elim
    · exact h
  have ui := normSq_eq_one_of_card χ val size i hi
  have uw := normSq_eq_one_of_card χ val size w hw
  have sw := real_square uw ((dual_value χ w).symm.trans (by rw [self]))
  have sqsum := square_zero χ i nonreal
  have per := support_perron χ ne
  rw [hs,sum_insert (by simp [Ne.symm ni,Ne.symm nd,Ne.symm nw]),
    sum_insert (by simp [Ne.symm di,Ne.symm wi]),sum_insert (by simp [Ne.symm wd]),
    sum_singleton,row_unit,dual_value,sw] at sqsum
  have pure : χ (GrothendieckRing.of i.rep) + conj (χ (GrothendieckRing.of i.rep)) = 0 := by
    have u := Complex.mul_conj (χ (GrothendieckRing.of i.rep))
    rw [ui,Complex.ofReal_one] at u
    apply sq_eq_zero_iff.mp
    linear_combination sqsum + 2 * u
  rw [hs,sum_insert (by simp [Ne.symm ni,Ne.symm nd,Ne.symm nw]),
    sum_insert (by simp [Ne.symm di,Ne.symm wi]),sum_insert (by simp [Ne.symm wd]),
    sum_singleton,row_unit,dual_value,
    fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Complex.ofReal_one,
    fusionFPDim_iso ℂ (fusionDualClassRepIso ℂ i),fusionFPDim_dual_rep] at per
  apply pair_impossible perfect w nw _ uw
  linear_combination per - (fusionFPDim ℂ i.rep : ℂ) * pure

end SmallRow
/-- Any integral codegree at most four forces an integer-valued row.
This includes the case of three equal complementary codegrees. -/
theorem integral_row_of_small
    (rank : Fintype.card (SimpleClass C) = 5)
    (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : 2 ≤ Module.finrank ℚ (dimensionField C))
    (χ : R) {n : ℕ} (h : dualCodegree χ = n) (small : n ≤ 4) :
    isIntegralRow χ := by
  by_cases sparse : (rowSupport χ).card ≤ 3
  · exact SmallRow.integral_of_sparse rank perfect deg χ h small sparse
  have le := card_support_le_codegree χ h
  obtain rfl : n = 4 := by omega
  have size : (rowSupport χ).card = 4 := by omega
  have ne := SmallRow.not_perron rank χ h small
  intro i
  by_cases hi : i ∈ rowSupport χ
  · have e := SmallRow.real_square (normSq_eq_one_of_card χ h size i hi)
      (SmallRow.real_of_four perfect χ ne h size i hi)
    rcases sq_eq_one_iff.mp e with e | e
    · exact ⟨1,by simp [e]⟩
    · exact ⟨-1,by simp [e]⟩
  · simp only [mem_rowSupport,not_not] at hi
    exact ⟨0,by simp [hi]⟩

end CatLib.RankFive
