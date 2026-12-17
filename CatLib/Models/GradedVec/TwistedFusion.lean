/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.Models.GradedVec.Twist

/-! # Tensor and pointed fusion structures on cocycle twists -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.TwistedGradedVec

universe u
variable {k G : Type u} [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)

/-- The cocycle associator and the chosen duals of inverse-degree lines. -/
instance pointedTensorStructure : PointedTensorCategory k (TwistedGradedVec ω hω) where
  toTensorCategory := TensorCategory.ofExisting k _
  pointed := pointed ω hω

/-- For finite `G` the cocycle twist is a pointed fusion category with the given associator. -/
instance pointedFusionStructure [Finite G] : PointedFusionCategory k (TwistedGradedVec ω hω) where
  toFusionCategory := FusionCategory.ofExisting k _
  pointed := (pointedTensorStructure ω hω).pointed

end CatLib.TwistedGradedVec
