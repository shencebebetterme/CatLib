/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:54:09 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Catalog
public import CatLib.Models.TambaraYamagami.CatalogRow
public import CatLib.Models.RankFive.Verification

/-! # Actual braidings for the rank-four and rank-five catalog rows

The order-three and order-four cyclic groups contain a nonzero double.
The Klein group is killed by two, so every realization has eight
braidings and sixteen choices of a braiding together with a ribbon. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory FusionTable

def cyclicThreeRow : CatalogRow (ZMod 3) (RankFour.Model.table_laws .tambaraYamagamiC3) :=
  ⟨cyclicThreeLabels,cyclicThree_table⟩

def cyclicFourRow : CatalogRow (ZMod 4) (RankFive.table_laws .tyC4) :=
  ⟨cyclicFourLabels,cyclicFour_table⟩

def kleinFourRow : CatalogRow (ZMod 2 × ZMod 2) (RankFive.table_laws .tyKlein) :=
  ⟨kleinFourLabels,kleinFour_table⟩

theorem cyclicThree_no_braiding (P : Realization ℂ (RankFour.Model.table_laws .tambaraYamagamiC3)) :
    IsEmpty (BraidedCategory P.C) := cyclicThreeRow.no_braiding 1 (by decide) P

theorem cyclicThree_no_braided :
    IsEmpty (BraidedRealization ℂ (RankFour.Model.table_laws .tambaraYamagamiC3)) :=
  cyclicThreeRow.no_braided 1 (by decide)

theorem cyclicThree_no_ribbon :
    IsEmpty (RibbonRealization ℂ (RankFour.Model.table_laws .tambaraYamagamiC3)) :=
  cyclicThreeRow.no_ribbon 1 (by decide)

theorem cyclicFour_no_braiding (P : Realization ℂ (RankFive.table_laws .tyC4)) :
    IsEmpty (BraidedCategory P.C) := cyclicFourRow.no_braiding 1 (by decide) P

theorem cyclicFour_no_braided : IsEmpty (BraidedRealization ℂ (RankFive.table_laws .tyC4)) :=
  cyclicFourRow.no_braided 1 (by decide)

theorem cyclicFour_no_ribbon : IsEmpty (RibbonRealization ℂ (RankFive.table_laws .tyC4)) :=
  cyclicFourRow.no_ribbon 1 (by decide)

theorem kleinFour_card_braidings (P : Realization ℂ (RankFive.table_laws .tyKlein)) :
    Nat.card (BraidedCategory P.C) = 8 := by
  rw [kleinFourRow.card_braidings]
  decide

theorem kleinFour_card_ribbonChoices (P : Realization ℂ (RankFive.table_laws .tyKlein)) :
    Nat.card (RibbonChoices P.C) = 16 := by
  rw [kleinFourRow.card_ribbonChoices]
  decide

end CatLib.TambaraYamagami
