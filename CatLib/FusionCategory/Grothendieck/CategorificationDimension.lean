/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FrobeniusPerron
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Global dimension of a categorification -/

@[expose] public section

open CategoryTheory

namespace CatLib

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every categorification of a table has the global dimension computed from its coefficients. -/
theorem globalFPDim_of_categorification {n : ℕ} {t : FusionTable n} {u d} (h : t.Laws u d)
    (Q : Categorification h.basedRingData ℂ C) : FusionCategory.globalFPDim ℂ C = t.globalFPDim := by
  have iso := (categorification_iff_isomorphic ℂ Q.indices h).mp ⟨Q⟩
  exact (categoryTable_globalFPDim ℂ Q.indices).symm.trans iso.globalFPDim_eq.symm

end CatLib
