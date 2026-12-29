/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:32:52 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.General
public import CatLib.Classification.RankFive.Integral.KleinTwenty
public import CatLib.Classification.RankFive.Integral.SeventyEight
public import CatLib.Classification.RankFive.NoTwistedS4
public import CatLib.GroupTheory.CyclicClassBound
public import CatLib.Models.FiniteGroupRepresentations.ClassNumber

/-! # Exhaustion of integral braided rank-five fusion rings

The ordinary integral classification leaves nine rules. The cyclic
Tambara–Yamagami rule and the non-self-dual table of dimension twenty-four
cannot carry a braiding. The global dimension distinguishes the remaining
seven. We also record a prime-factor bound for symmetric categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- A large prime factor of the global dimension of a symmetric fusion
category is bounded in terms of the rank alone. -/
theorem prime_le_of_symmetric {C : Type*} [Category* C] [FusionCategory ℂ C]
    [SymmetricCategory C] {n p : ℕ} (order : fusionGlobalFPDim (C := C) ℂ = n)
    (hp : p.Prime) (dvd : p ∣ n) (small : n < p ^ 2) :
    4 * p ≤ (Nat.card (SimpleClass C) + 1) ^ 2 := by
  obtain ⟨G,grp,fin,z,central,square,⟨E⟩⟩ := exists_super_rep_equivalence C
  let : BraidedCategory (FDRep ℂ G) :=
    (Tannaka.representationSymmetry ℂ z central square).toBraidedCategory
  have eq : Nat.card G = n := by
    have h : (Nat.card G : ℝ) = n :=
      (globalFPDim ℂ G).symm.trans ((fusionGlobalFPDim_equivalence ℂ E.equiv).symm.trans order)
    exact_mod_cast h
  rw [Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv),rank_eq_classNumber G]
  exact prime_le_of_card_lt_sq hp (eq.symm ▸ dvd) (eq.symm ▸ small)

namespace RankFive
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

namespace IntegralRule

theorem coverage_order (rank : Nat.card (SimpleClass C) = 5)
    (int : IsIntegralFusion (C := C) ℂ) :
    ∃ r : IntegralRule, Relabels (categoryRule ℂ C) r.table ∧
      fusionGlobalFPDim (C := C) ℂ = r.order := by
  obtain ⟨r,⟨dim,h⟩,_⟩ := Integral.classification_order rank int
  rcases h with rel|⟨_,rel⟩|⟨_,rel⟩
  · exact ⟨r,rel,dim⟩
  · exact (Integral.no_cyclic_four rel).elim
  · exact (no_lpr24 rel).elim

/-- There are precisely seven possible fusion tables, up to relabeling,
for integral braided fusion categories of rank five. -/
theorem coverage (rank : Nat.card (SimpleClass C) = 5)
    (int : IsIntegralFusion (C := C) ℂ) :
    ∃! r : IntegralRule, Relabels (categoryRule ℂ C) r.table := by
  obtain ⟨r,rel,_⟩ := coverage_order rank int
  exact ⟨r,rel,fun _ h => eq_of_relabels (h.symm.trans rel)⟩

/-- Global dimension distinguishes these seven rows. -/
theorem relabels_iff_order (rank : Nat.card (SimpleClass C) = 5)
    (int : IsIntegralFusion (C := C) ℂ) (r : IntegralRule) :
    Relabels (categoryRule ℂ C) r.table ↔ fusionGlobalFPDim (C := C) ℂ = r.order := by
  obtain ⟨s,rel,ord⟩ := coverage_order rank int
  constructor
  · intro h
    rw [eq_of_relabels (h.symm.trans rel)]
    exact ord
  · intro h
    rw [order_injective (Nat.cast_injective (R := ℝ) (h.symm.trans ord))]
    exact rel

theorem numbering (rank : Nat.card (SimpleClass C) = 5)
    (int : IsIntegralFusion (C := C) ℂ) (r : IntegralRule)
    (h : fusionGlobalFPDim (C := C) ℂ = r.order) :
    ∃ e : Fin 5 ≃ SimpleClass C, categoryTable ℂ e = r.table :=
  ((relabels_iff_order rank int r).mpr h).exists_categoryTable

end IntegralRule
end RankFive
end CatLib
