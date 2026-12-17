/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.Models.GradedVec.Categories

/-! # Tensor and pointed fusion structures on graded vector spaces -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.GradedVec

universe u
variable (k G : Type u) [Field k] [Group G]

/-- Convolution and the duals of inverse-degree lines give a tensor category over `k`. -/
instance pointedTensorStructure : PointedTensorCategory k (GradedVec k G) where
  toTensorCategory := TensorCategory.ofExisting k _
  pointed := simple_tensorInvertible k G (lineTensorIso k) (lineUnitIso k G)

/-- For a finite grading group the homogeneous lines are all simple objects and
are tensor-invertible. -/
instance pointedFusionStructure [Finite G] : PointedFusionCategory k (GradedVec k G) where
  toFusionCategory := FusionCategory.ofExisting k _
  pointed := (pointedTensorStructure k G).pointed

end CatLib.GradedVec
