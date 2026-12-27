/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:20:35 +08:00
-/
module

public import CatLib.Models.WZW.AllTypes
public import CatLib.Modular.PositiveInvertible

/-! # Positivity of WZW ribbons -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- The positive Weyl sine products identify all WZW ribbon dimensions
with the corresponding Frobenius–Perron dimensions. -/
theorem WZW.quantumModel_positive (t : WZW.DynkinType) (k : ℕ) :
    PositiveRibbon (RibbonCategory.ribbon (C := WZW.W t k)) := by
  apply (positiveRibbon_iff _).mpr
  intro i
  obtain ⟨a,rfl⟩ := (WZW.quantumModel t k).labels.surjective i
  exact ⟨_, a.qdim_pos, WZW.quantumModel_qdim t k a⟩

end CatLib
