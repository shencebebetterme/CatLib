/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:52:43 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixTensor
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import CatLib.TensorCategory.Deligne.PurePairs
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion

/-! # The matrix model of the Deligne product

Apply the general recognition theorem to the exterior functor, keeping
the matrix duals. The object and field universes are independent of the
common morphism universe. This generalizes the construction of Ce Shen
in `CatLib.FusionCategory.DeligneProduct`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory TensorCategory
universe v
variable (k : Type*) [Field k] [IsAlgClosed k]
    (C D : Type*) [Category.{v} C] [Category.{v} D]

/-- EGNO 4.6.2. The product of multifusion categories is multifusion. -/
@[instance_reducible] def multifusionProductCategory
    [MultifusionCategory k C] [MultifusionCategory k D] :
    MultifusionCategory k (FusionProduct k C D) := by
  let := AdmitsMultifusion.ofExisting k C
  let := AdmitsMultifusion.ofExisting k D
  let := (isDeligneProduct_purePairs k C D).isMultifusion
  exact AdmitsMultifusion.withDuals k _

/-- The unit is simple for two fusion categories. -/
@[instance_reducible] def fusionProductCategory
    [FusionCategory k C] [FusionCategory k D] :
    FusionCategory k (FusionProduct k C D) := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  let := (isDeligneProduct_purePairs k C D).isFusion
  exact AdmitsFusion.withDuals k _

end CatLib.DeligneTensorProduct
