/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:49:27 +08:00
-/
module

public import CatLib.Models.Ising
public import CatLib.Models.Ising.Fusion
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # The modular fusion structure on the Ising category -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace CatLib.Ising

/-- The original fusion and braiding, with the ribbon used in `sMatrix_eq`. -/
instance modularFusionCategory : ModularFusionCategory ℂ Category := by
  letI : BraidedFusionCategory ℂ Category := .ofExisting ℂ Category
  letI : PremodularCategory ℂ Category := .ofRibbon ℂ ribbon
  exact .ofModular ℂ modular

end CatLib.Ising
