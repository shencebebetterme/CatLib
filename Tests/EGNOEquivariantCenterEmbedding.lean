/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:47:41 +08:00
-/
import CatLib.TensorCategory.Equivariantization.CentralizingDimension

/-! EGNO 8.23.13. Detecting the centralizer by FP dimension also computes its intrinsic dimension. -/

open CatLib.EquivariantObject

#check centerEssImage_iff_centralizes
#check centerCategoricalDim_of_centralizing_embedding
#print axioms centerEssImage_iff_centralizes
#print axioms centerCategoricalDim_of_centralizing_embedding

