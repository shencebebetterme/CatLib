/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:15:37 +08:00
-/
module

public import CatLib.Models.RankFour.Membership
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionRing.Table.CoefficientBound

/-! # Recovering the numbered table and its invariants from the based ring -/

@[expose] public section
namespace CatLib.RankFour.Model.Represents
open CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {m : Model}

/-- Use the identification of the distinguished bases itself to number
the simples. The rank need not be supplied separately. -/
theorem numbering (rep : m.Represents C) :
    ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = m.table := by
  obtain ⟨data⟩ := rep
  let Q : FusionTable.Realization ℂ m.table_laws := ⟨C,data⟩
  let := Fintype.ofEquiv (Fin 4) Q.identification.indices
  exact ⟨Q.identification.indices,Q.categoryTable_indices⟩

theorem globalFPDim_eq (rep : m.Represents C) :
    fusionGlobalFPDim (C := C) ℂ = m.table.globalFPDim := by
  obtain ⟨e,he⟩ := rep.numbering
  rw [← categoryTable_globalFPDim ℂ e,he]

theorem multiplicity_le (rep : m.Represents C) (X Y Z : SimpleClass C) :
    fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ m.table.multiplicity := by
  obtain ⟨e,he⟩ := rep.numbering
  obtain ⟨i,rfl⟩ := e.surjective X
  obtain ⟨j,rfl⟩ := e.surjective Y
  obtain ⟨k,rfl⟩ := e.surjective Z
  exact he ▸ (categoryTable ℂ e).coefficient_le_multiplicity i j k

end CatLib.RankFour.Model.Represents
