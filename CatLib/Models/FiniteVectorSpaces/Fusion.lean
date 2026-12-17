/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.Models.FiniteVectorSpaces
public import CatLib.TensorCategory.Braided.SymmetricFusion

/-! # Symmetric fusion structure on finite-dimensional vector spaces -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FiniteVectorSpaces

universe u
variable (k : Type u) [Field k]

/-- The usual tensor product and symmetry, with the duals supplied by finite dimensionality. -/
instance symmetricFusionStructure : SymmetricFusionCategory k (FGModuleCat.{u} k) := by
  letI : RigidCategory (FGModuleCat.{u} k) := rigid k
  letI := FusionCategory.ofExisting k (FGModuleCat.{u} k)
  exact SymmetricFusionCategory.ofExisting k _

end CatLib.FiniteVectorSpaces
