/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:58:27 +08:00
-/
module

public import CatLib.Models.IzumiXu.FreeProducts
public import CatLib.FusionCategory.Grothendieck.Exhaustion
public import CatLib.Models.RankFive.Dimension

/-! # The rank-five Izumi equivariantization

The maximal global dimension on the rank-five catalogue is attained
by a fusion category. The construction uses the inversion action on
Izumi's multiplicity-six C₃ solution. No realization or action is
assumed as input.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Reflection
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject FusionMultiplicity
open CatLib.CyclicTwo (Two)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


def numbering : Fin 5 ≃ SimpleClass Fixed :=
  (RankFive.table_laws .izumiEquivariantization).numberingOfSimples ℂ model product squares

theorem catalog : categoryTable ℂ numbering = row :=
  (RankFive.table_laws .izumiEquivariantization).table_of_simples ℂ model product squares

def realization : FusionTable.Realization.{1,0} ℂ (RankFive.table_laws .izumiEquivariantization) :=
  .ofTable ℂ _ Fixed numbering catalog

theorem rank : Nat.card (SimpleClass Fixed) = 5 :=
  (Nat.card_congr numbering.symm).trans (Nat.card_fin _)

theorem fpDim (i : Fin 5) :
    fusionFPDim ℂ (numbering i).rep = RankFive.extremalDimension i := by
  rw [← categoryTable_fpDim ℂ numbering,catalog]
  exact RankFive.extremal_character.fpDim_eq i

theorem global_dimension :
    fusionGlobalFPDim (C := Fixed) ℂ = 48 + 24 * Real.sqrt 3 := by
  rw [← categoryTable_globalFPDim ℂ numbering,catalog]
  exact (RankFive.sharp_global_dimension .izumiEquivariantization).2.mpr rfl

end CatLib.IzumiXu.Reflection
