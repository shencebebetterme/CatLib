/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.Models.RepS3.Recoupling

/-! # Fusion structure on the orthogonal recoupling model of Rep(S₃) -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.RepS3.Orthogonal

/-- The fusion structure with the model's specified tensor product and chosen duals. -/
instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

end CatLib.RepS3.Orthogonal
