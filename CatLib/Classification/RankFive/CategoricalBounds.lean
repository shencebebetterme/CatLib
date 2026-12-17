/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Grothendieck.CategorificationDimension
public import CatLib.Models.RankFive.Dimension
public import CatLib.Classification.RankFive.Subcategory

/-! # Consequences for rank-five categorifications -/

@[expose] public section

open CategoryTheory

namespace CatLib

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem RankFive.global_bound_of_categorification (m : RankFive.Model)
    (Q : Categorification (RankFive.table_laws m).basedRingData ℂ C) :
    FusionCategory.globalFPDim ℂ C ≤ 48 + 24 * Real.sqrt 3 ∧
    (FusionCategory.globalFPDim ℂ C = 48 + 24 * Real.sqrt 3 ↔ m = .izumiEquivariantization) := by
  rw [globalFPDim_of_categorification (RankFive.table_laws m) Q]
  exact RankFive.sharp_global_dimension m

/-- No complex rank-five fusion category contains either of these rank-three fusion tables. -/
theorem RankFive.category_excludes_ising_and_halfE6 (e : Fin 5 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (m : ℕ) (hm : m = 0 ∨ m = 2) :
    ¬ (categoryTable ℂ e).Contains (RankThree.selfDualTable 1 0 m 0) := by
  exact RankFive.excludes_ising_and_halfE6 (d := fun i => e.symm (fusionDualClass ℂ (e i)))
    (by simpa only [← hu, Equiv.symm_apply_apply] using categoryTable_laws ℂ e) m hm

end CatLib
