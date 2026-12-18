/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:06:48 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Stabilizer

/-! # Fourth powers in dimensions of nondegenerate braided categories -/

@[expose] public section
noncomputable section
namespace CatLib.CommonDivisor
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
local notation "U" => fusionUniversalGradingGroup k C
local notation "γ" => fusionUniversalGrading k C
local notation "P" => ClosedSimpleClasses.invertibles k C
local notation "B" => fusionBasedRingData (C := C) k

attribute [local instance] Abelian.hasFiniteBiproducts
variable [CharZero k] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

/-- The number of universal degrees equals the number of invertible simples. -/
theorem universal_card (nd : IsMugerNondegenerate C) :
    Nat.card (fusionUniversalGradingGroup k C) = (Finset.univ.filter (P).mem).card := by
  let := fusionUniversalGradingGroup_finite k C
  let := Fintype.ofFinite (U)
  have e : (P).centralizer.property = (γ).neutralClasses.property := by
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,
      ClosedSimpleClasses.invertibles_property,(adjoint_pointed_centralizers (k := k) nd).2,
      ← fusionUniversalGrading_neutral k C]
    rfl
  have eq : (P).centralizer = (γ).neutralClasses :=
    le_antisymm ((ClosedSimpleClasses.property_le_iff ..).mp e.le)
      ((ClosedSimpleClasses.property_le_iff ..).mp e.ge)
  have dim := (P).fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rw [eq,(γ).faithful_iff_fpDim.mp (fusionUniversalGrading_faithful k C),
    ClosedSimpleClasses.fpDim_eq_card_of_invertible k (P) (fun _ hg => hg)] at dim
  have c := mul_right_cancel₀ (γ).neutralClasses.fpDim_pos.ne' dim
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast c.symm

/-- Counting invertibles by degree leaves an empty fiber if two invertibles
belong to the neutral component. -/
theorem missing_degree (nd : IsMugerNondegenerate C)
    {j : SimpleClass C} (inv : IsTensorInvertible j.rep)
    (hj : (γ).degree j = 1) (ne : j ≠ fusionUnitClass k) :
    ∃ g, ∀ i : SimpleClass C, (γ).degree i = g → ¬ IsTensorInvertible i.rep := by
  let := fusionUniversalGradingGroup_finite k C
  let := Fintype.ofFinite (U)
  let f : {i // (P).mem i} → (U) := fun i => (γ).degree i.val
  by_contra! H
  have sur : Function.Surjective f := by
    intro g
    obtain ⟨i,e,hi⟩ := H g
    exact ⟨⟨i,hi⟩,e⟩
  have card : Fintype.card {i // (P).mem i} = Fintype.card (U) := by
    rw [← Nat.card_eq_fintype_card (α := U),universal_card nd,Fintype.card_subtype]
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,card⟩).injective
  exact ne (congrArg Subtype.val (inj (a₁ := ⟨j,inv⟩) (a₂ := ⟨_,(P).unit⟩)
    (hj.trans (show (γ).degree (fusionUnitClass k) = 1 from (γ).neutralClasses.unit).symm)))

/-- If q divides all noninvertible simple dimensions and at least one
such simple exists, then q⁴ divides the global FP dimension. -/
theorem fourth_power (nd : IsMugerNondegenerate C) (d : SimpleClass C → ℕ)
    (hd : ∀ i, fusionFPDim k i.rep = d i) {q N : ℕ}
    (hq : 1 < q) (div : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → q ∣ d i)
    (dim : fusionGlobalFPDim (C := C) k = N) {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    q^4 ∣ N := by
  let := fusionUniversalGradingGroup_finite k C
  let := Fintype.ofFinite (U)
  obtain ⟨j,inv,hj,ne,_⟩ := exists_neutral d hd hq div hi
  obtain ⟨g,hg⟩ := missing_degree (k := k) nd inv hj ne
  let m := ∑ l, if (γ).degree l = g then d l ^ 2 else 0
  have dm : q^2 ∣ m := by
    apply Finset.dvd_sum
    intro l _
    split
    · exact pow_dvd_pow_of_dvd (div l (hg l ‹_›)) 2
    · exact dvd_zero _
  have eq : N = (Finset.univ.filter (P).mem).card * m := by
    have e := (γ).faithful_iff_fpDim.mp (fusionUniversalGrading_faithful k C)
    rw [dim,(γ).fpDim_neutralClasses,← (B).componentFPDim_eq_neutral (γ)
      (fusionBasedRingData_isFusion k).2 (fusionUniversalGrading_faithful k C) g,
      BasedRingData.componentFPDim] at e
    rw [← universal_card nd,Nat.card_eq_fintype_card]
    have s (l : SimpleClass C) : (B).fpDim ((B).basis l) = d l := by
      rw [← hd,fusionFPDim_eq_basedRing,fusionObjectClass_rep]; rfl
    simp only [s] at e
    unfold m
    exact_mod_cast e
  have dl : q^2 ∣ (Finset.univ.filter (P).mem).card := by
    have total : ∑ l, d l ^ 2 = N := by
      rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))] at dim
      simp only [Equiv.refl_apply,hd] at dim
      exact_mod_cast dim
    have piece : ∑ l ∈ Finset.univ.filter (P).mem, d l ^ 2 = (Finset.univ.filter (P).mem).card := by
      have t : ∀ l ∈ Finset.univ.filter (P).mem, d l ^ 2 = 1 := by
        intro l hl
        have E := fusionFPDim_rep_of_invertible k l (Finset.mem_filter.mp hl).2
        rw [hd] at E
        rw [show d l = 1 by exact_mod_cast E,one_pow]
      rw [Finset.sum_congr rfl t]; simp
    have all : q^2 ∣ N := eq.symm ▸ dvd_mul_of_dvd_right dm _
    rw [← total,← Finset.sum_filter_add_sum_filter_not _ (P).mem,piece] at all
    exact (Nat.dvd_add_left (Finset.dvd_sum fun l hl =>
      pow_dvd_pow_of_dvd (div l (Finset.mem_filter.mp hl).2) 2)).mp all
  rw [eq,show 4 = 2+2 by rfl,pow_add]
  exact mul_dvd_mul dl dm

end CatLib.CommonDivisor
