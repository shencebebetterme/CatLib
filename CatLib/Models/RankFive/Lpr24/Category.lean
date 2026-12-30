/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:38:08 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.IntegralCharacter
public import CatLib.Models.RankFive.Lpr24.Channels
public import CatLib.Models.RankFive.Lpr24.Inverses
public import CatLib.Models.RankFive.Lpr24.Pentagon
public import CatLib.Models.RankFive.Verification
public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.FusionMultiplicity.VariableNumbering

/-! # A non-self-dual rank-five complex fusion category of dimension 24 -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open CategoryTheory FusionMultiplicity Cyclotomic24

/-- In the homogeneous bases, the associator and its inverse use
conjugate entries with the same pair of path arguments. -/
def recoupling : rules.Recoupling ℂ :=
  evaluation.recoupling channels rfl rows columns pentagon triangle

/-- The three-dimensional labels are dual to one another. -/
def form : rules.RigidForm ℂ where
  data := recoupling
  dual := dual
  invol := dual_involutive
  uniqueVac := unique_vacuum
  invertible a := isUnit_iff_ne_zero.mpr (vacuum_ne a)
  snake := snake

abbrev Category := recoupling.Space

instance : RigidCategory Category := form.rigid

instance fusionStructure : FusionCategory ℂ Category := form.fusion

def labels : Fin 5 ≃ SimpleClass Category := recoupling.numbering (Equiv.refl Label)

theorem table : categoryTable ℂ labels = RankFive.table .lpr24 :=
  channels.categoryTable_numbering recoupling (Equiv.refl Label)

/-- The actual category with its based Grothendieck ring identification. -/
def realization : FusionTable.Realization.{1, 0} ℂ (table_laws .lpr24) :=
  .ofTable ℂ _ Category labels table

theorem dual_label (i : Label) : labels (dual i) = fusionDualClass ℂ (labels i) :=
  ((table_laws .lpr24).simple_labels ℂ labels table).2 i

theorem nonselfdual : fusionDualClass ℂ (labels 3) ≠ labels 3 := by
  rw [← dual_label, labels.injective.ne_iff]
  decide +kernel

theorem character : (categoryTable ℂ labels).DimensionCharacter (fun i => (dimension i : ℝ)) := by
  rw [table]
  exact table_character

theorem fpDim (i : Label) : fusionFPDim ℂ (labels i).rep = dimension i :=
  table_character.simple_dimension ℂ table i

theorem globalFPDim : fusionGlobalFPDim (C := Category) ℂ = 24 := by
  rw [← categoryTable_globalFPDim ℂ labels,table]
  exact table_global

end CatLib.RankFive.Lpr24
