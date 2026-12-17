/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations
public import CatLib.TensorCategory.Braided.SymmetricFusion

/-! # Symmetric fusion structure on finite-dimensional representations -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FiniteGroupRepresentations

universe u
variable (k G : Type u) [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- The usual tensor product and symmetry, with the duals supplied by finite dimensionality. -/
instance symmetricFusionStructure : SymmetricFusionCategory k (FDRep k G) := by
  letI : RigidCategory (FDRep k G) := rigid k G
  letI := FusionCategory.ofExisting k (FDRep k G)
  exact SymmetricFusionCategory.ofExisting k _

end CatLib.FiniteGroupRepresentations
