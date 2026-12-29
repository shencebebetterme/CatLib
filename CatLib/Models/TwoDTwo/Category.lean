/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:51:35 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.Models.TwoDTwo.Channels
public import CatLib.Models.TwoDTwo.Pentagon

/-! # The complex fusion category for the 2D2 table -/

@[expose] public section
noncomputable section
namespace CatLib.TwoDTwo
open CategoryTheory FusionMultiplicity

/-- The two-slot associator extended by zero outside the admissible paths. -/
def recoupling : rules.Recoupling ℂ :=
  evaluation.recoupling channels rfl rows columns pentagon triangle

abbrev Category := recoupling.Space

instance : RigidCategory Category :=
  recoupling.rigid unique_vacuum vacuum_ne (fun _ => rfl)

instance fusionStructure : FusionCategory ℂ Category :=
  FusionCategory.ofExisting ℂ Category

/-- The homogeneous lines are ordered as 1, α, ρ, αρ. -/
def labels : Fin 4 ≃ SimpleClass Category := recoupling.numbering (Equiv.refl Label)

theorem table : categoryTable ℂ labels = RankFour.Model.evenPart2D2.table := by
  funext a b c
  rw [labels, recoupling.categoryTable_numbering]
  exact channels.slots_card a b c

/-- A categorification with both the numbered simple objects and the
identification of their based Grothendieck ring. -/
def realization : FusionTable.Realization.{1, 0} ℂ RankFour.Model.evenPart2D2.table_laws :=
  .ofTable ℂ _ Category labels table

end CatLib.TwoDTwo
