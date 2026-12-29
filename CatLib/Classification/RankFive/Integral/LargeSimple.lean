/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:15:46 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Sieve
public import CatLib.FusionCategory.NearIntegral.Table
public import CatLib.FusionCategory.NearIntegral.Integral

/-! # Braided categories with a single dominant noninvertible simple

If the complement of a fusion subcategory consists of a single simple
accounting for more than three quarters of the squared dimension, the
braiding is symmetric. The strict inequality matters at dimension 48.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Finset MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- The nonsymmetric integral alternatives have index at most four. -/
theorem IsNearIntegralAt.symmetric_of_three_quarters {ρ : SimpleClass C}
    (h : IsNearIntegralAt ℂ ρ) (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (large : 3 * fusionGlobalFPDim (C := C) ℂ < 4 * fusionFPDim ℂ ρ.rep ^ 2) :
    ∀ X Y : C, Centralizes X Y := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨p,hs⟩ := BalancedCover.spherical_of_weaklyIntegral C weak
  let r := ribbonOfSphericalPivot ℂ p hs
  have total := h.global_real
  have pos := fusionGlobalFPDim_pos (C := C)
  have central : ∀ i, i ≠ ρ → (centralizerClasses ℂ (⊤ : ObjectProperty C)).mem i := by
    intro i ne
    by_contra nt
    have eq := (h.nontransparent_case r ne nt).2.1
    linarith
  by_contra ns
  rcases h.integral_alternatives r central ns weak with ⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩ <;>
    linarith

namespace RankFive.Integral
variable {q : Residual}

theorem Witness.weak (w : Witness C q) : IsWeaklyIntegralFusion (C := C) ℂ :=
  ⟨q.record.profile.total,by rw [Int.cast_natCast,w.total]⟩

theorem Witness.near (w : Witness C q) (ne : q ≠ .dim78) :
    IsNearIntegralAt ℂ (w.e 4) := by
  have closed : ∀ i j, i ≠ 4 → j ≠ 4 → q.record.rule i j 4 = 0 := by
    cases q <;> first | contradiction | decide +kernel
  exact w.laws.nearIntegralAt w.e w.rule 4 (by decide) closed

theorem Witness.symmetric_of_large (w : Witness C q) (ne : q ≠ .dim78)
    (other : q ≠ .dim48) : ∀ X Y : C, Centralizes X Y := by
  apply (w.near ne).symmetric_of_three_quarters w.weak
  rw [w.total,w.dims]
  have big : 3 * q.record.profile.total < 4 * q.record.profile.dims 4 ^ 2 := by
    cases q <;> first | contradiction | decide +kernel
  exact_mod_cast big

/-- The complementary rank-four category would have dimension fifteen.
No class equation of length at most four has this total. -/
theorem Witness.not_dim240 (w : Witness C .dim240) : False := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨S,mem⟩ := w.near (by decide)
  let := S.fusionCategory
  let j := w.e 4
  have labels : univ.filter S.mem = univ.erase j := by ext; simp [mem,j]
  have rank : Nat.card (SimpleClass S.Category) ≤ 4 := by
    rw [Nat.card_congr S.simpleEquiv, Nat.card_eq_fintype_card]
    change Fintype.card {i // S.mem i} ≤ 4
    rw [Fintype.card_subtype, labels, card_erase_of_mem (mem_univ _),card_univ,
      ← Fintype.card_congr w.e,Fintype.card_fin]
  have dim : S.fpDim = ((15 : ℕ) : ℝ) := by
    have total : fusionGlobalFPDim (C := C) ℂ = ((240 : ℕ) : ℝ) := w.total
    have high : fusionFPDim ℂ j.rep = ((15 : ℕ) : ℝ) := w.dims 4
    rw [ClosedSimpleClasses.fpDim_eq_sum,labels]
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))] at total
    simp only [Equiv.refl_apply] at total
    rw [← sum_erase_add _ _ (mem_univ j),high] at total
    norm_num at total ⊢
    linarith
  obtain ⟨n,f,hn,mass,unit,good⟩ :=
    FusionCenter.Restriction.exists_class_equation (C := S.Category) dim
  exact (show 15 ∉ totals 4 1 1 1 by decide +kernel)
    (mem_of_class_equation f (hn.trans rank) mass unit good)

end RankFive.Integral
end CatLib
