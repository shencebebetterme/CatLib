/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:04:16 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Matrices
public import CatLib.CategoryTheory.Dagger.Deligne.Pairs
public import CatLib.TensorCategory.Deligne.PurePairs
public import CatLib.TensorCategory.Unitary.Sections

/-! # Unitarity of the exterior product
The two steps of the Deligne presentation are dagger functors with unitary
tensor constraints. No rigidity or finiteness assumption is needed.
-/

@[expose] public section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (C D : Type*) [Category* C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [DaggerLinear C] [MonoidalCategory C]
    [MonoidalPreadditive C]

theorem matrixEmbedding : IsUnitary (Mat_.embedding C) where
  map _ := by funext i j; rfl
  unit := DaggerCategory.dagger_id _
  tensor X Y := by funext i j; exact DaggerCategory.dagger_id _

variable [MonoidalLinear ℂ C] [Category* D] [Preadditive D] [Linear ℂ D] [DaggerCategory D] [DaggerLinear D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]

theorem exterior : IsUnitary (LinearTensorProduct.exterior ℂ C D) where
  map _ := rfl
  unit := DaggerCategory.dagger_id _
  tensor _ _ := DaggerCategory.dagger_id _

theorem purePairs : IsUnitary (DeligneTensorProduct.purePairs ℂ C D) :=
  (exterior C D).comp (matrixEmbedding _)

end CatLib.Unitary
