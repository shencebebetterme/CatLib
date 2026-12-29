/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:26:06 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # Recovering simple labels from a comparison of fusion rules -/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory

variable {K : Type*} [Field K] {C : Type*} [Category* C] [Abelian C] [Linear K C]
    [MonoidalCategory C] {n : ℕ} {t : FusionTable n}

/-- A relabelling of the unnumbered coefficients gives actual labels for
the specified table, with no rigidity or splitting hypotheses. -/
theorem Relabels.exists_categoryTable (h : Relabels (categoryRule K C) t) :
    ∃ e : Fin n ≃ SimpleClass C, categoryTable K e = t := by
  obtain ⟨e,w⟩ := h.symm
  exact ⟨e,funext fun i => funext fun j => funext fun l => (w i j l).symm⟩

theorem relabels_iff_exists_categoryTable :
    Relabels (categoryRule K C) t ↔ ∃ e : Fin n ≃ SimpleClass C, categoryTable K e = t := by
  refine ⟨Relabels.exists_categoryTable,?_⟩
  rintro ⟨e,rfl⟩
  exact (categoryTable_relabels K e).symm

end CatLib.FusionTable
