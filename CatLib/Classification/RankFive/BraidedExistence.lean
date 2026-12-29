/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:03:46 +08:00
-/
module

public import CatLib.Classification.Sphericality
public import CatLib.TensorCategory.Ribbon.Spherical

/-! # Ribbon existence for arbitrary braidings through rank five -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter

/-- A braiding on a complex fusion category of rank at most five
always extends to a ribbon structure, including degenerate braidings. -/
theorem LowRankModular.ribbon_of_rank_le_five
    {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (h : Nat.card (SimpleClass C) ≤ 5) : Nonempty (RibbonStructure C) := by
  obtain ⟨p,hp⟩ := spherical_of_rank_le_five h
  exact ⟨ribbonOfSphericalPivot ℂ p hp⟩

end CatLib
