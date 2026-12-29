/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:26:50 +08:00
-/
module

public import CatLib.Classification.Modular.EtaleRepresentation

/-! # The action of toric modular data on the two Lagrangians

There are two marked S and T symmetries when the electric and magnetic
dimensions agree, and one for mixed signs. The same criterion applies
to autoequivalences preserving the entire ribbon.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Toric
open CategoryTheory FusionCenter
open Label (toric)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (E : LinearBraidedEquivalence ℂ toric.Model C) (r : RibbonStructure C)
include E

theorem modular : r.IsModular ℂ :=
  r.isModular_iff_isMugerNondegenerate.mpr (nondegenerate E)

theorem positive_exchange (h : PositiveRibbon r) :
    TensorCategory.PreservesTwist (exchange E).equiv.functor r.θ r.θ :=
  h.map_app h (exchange E).equiv.functor (exchange E).equiv.fullyFaithfulFunctor

theorem data_exchange_iff :
    (∃ e : ModularDataEquiv ℂ r r,
      e.etaleEquiv (modular E r) (by rw [rank E]; decide) (electric E) = magnetic E) ↔
      toric.character E r Klein.x = toric.character E r Klein.y := by
  rw [(modular E r).etaleData_orbit (by rw [rank E]; decide),
    ← exchange_preserves_iff, exchange_preserves_iff_trivialTwist]
  simp

theorem mixed_iff_signs :
    (ribbonLabel 1).ribbon.EquivalentOver ℂ r ↔ (signs E r).1 ≠ (signs E r).2 := by
  rw [mixed_iff, Ne, ← root_injective.eq_iff, signs_fst, signs_snd]
  refine ⟨?_, fun h => ⟨E, h⟩⟩
  rintro ⟨F, h⟩ eq
  have a := card_ribbon_of_equal E r eq
  have b := card_ribbon_of_ne F r h
  omega

/-- The two automorphism counts and the two numbers of orbits of
algebra classes, with the latter ordered as braided then ribbon. -/
theorem counts :
    (Nat.card (r.autoSubgroup ℂ), Nat.card (ModularDataEquiv ℂ r r),
      Nat.card (MulAction.orbitRel.Quotient (BraidedAutEquivClass ℂ C)
        (CondensableAlgebraClass ℂ C)),
      Nat.card (MulAction.orbitRel.Quotient (r.autoSubgroup ℂ) (CondensableAlgebraClass ℂ C))) =
      if (signs E r).1 = (signs E r).2 then (2, 2, 2, 2) else (1, 1, 2, 3) := by
  have lo : 2 ≤ Nat.card (SimpleClass C) := by rw [rank E]; decide
  have hi : Nat.card (SimpleClass C) ≤ 5 := by rw [rank E]; decide
  have m := modular E r
  have na : ¬ IsCompletelyAnisotropic ℂ C :=
    fun h => electric_ne_bot E ((completelyAnisotropic_iff_subsingleton.mp h).elim _ _)
  rw [← Nat.card_congr (m.pointedAutoEquiv hi (toric.pointed_of_equivalence E)).toEquiv,
    m.card_braided_condensable_orbits lo hi, m.card_ribbon_condensable_orbits lo hi, ite_eq_right na]
  by_cases h : (signs E r).1 = (signs E r).2
  · have eq : toric.character E r Klein.x = toric.character E r Klein.y := by
      rw [← signs_fst, ← signs_snd, h]
    rw [ite_eq_right (mt (mixed_iff_signs E r).mp (not_not.mpr h)), ite_eq_left h, card_ribbon_of_equal E r eq]
  · have ne : toric.character E r Klein.x ≠ toric.character E r Klein.y := by
      rw [← signs_fst, ← signs_snd, Ne, root_injective.eq_iff]
      exact h
    rw [ite_eq_left ((mixed_iff_signs E r).mpr h), ite_eq_right h, card_ribbon_of_ne E r ne]

end CatLib.LowRankPointed.Toric
