/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:15:37 +08:00
-/
module

public import CatLib.Models.RankFour.Membership
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.Grothendieck.RuleBounds

/-! # Recovering the numbered table and its invariants from the based ring -/

@[expose] public section
namespace CatLib.RankFour.Model.Represents
open CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {m : Model}

theorem relabels (rep : m.Represents C) :
    FusionTable.Relabels (categoryRule ℂ C) m.table := by
  let := SimpleClass.fintype ℂ C
  exact (categorification_iff_relabels ℂ m.table_laws).mp rep

/-- Recover a numbering from the based-ring identification. -/
theorem numbering (rep : m.Represents C) :
    ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = m.table :=
  rep.relabels.exists_categoryTable

theorem globalFPDim_eq (rep : m.Represents C) :
    fusionGlobalFPDim (C := C) ℂ = m.table.globalFPDim :=
  rep.relabels.global_dimension

theorem multiplicity_le (rep : m.Represents C) (X Y Z : SimpleClass C) :
    fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ m.table.multiplicity :=
  rep.relabels.coefficient_le X Y Z

end CatLib.RankFour.Model.Represents
