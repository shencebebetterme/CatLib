/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:39:30 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Tensor
public import CatLib.Algebra.Cosimplicial.Tangent.Coefficients
public import CatLib.CategoryTheory.Linear.ModuleObjects.DualNumbers


/-! # Dual numbers as tensoring a cosimplicial algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

open scoped TensorProduct DualNumber
open ModuleObjects
variable (E : CosimplicialObject (AlgCat.{u} R))

/-- The two coordinates are respectively the constant and first-order terms. -/
def tensorDual : AlgebraIso (extend E) (tensor R[ε] E) where
  app I := ModuleObjects.Dual.tensorEquiv R (E.obj I)
  natural {I J} f x := by
    change D (E.obj I) at x
    change (tensor R[ε] E).map f (ModuleObjects.Dual.toTensor R (E.obj I) x) =
      ModuleObjects.Dual.toTensor R (E.obj J) ((extend E).map f x)
    rw [Dual.toTensor_apply, Dual.toTensor_apply, map_add, tensor_tmul, tensor_tmul]
    rfl

end CatLib.Cosimplicial.Tangent
