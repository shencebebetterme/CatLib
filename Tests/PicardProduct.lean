/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:26:12 +08:00
-/
import CatLib.TensorCategory.Center.PicardProduct
import CatLib.TensorCategory.Center.NondegeneratePicard

/-! The positive Picard boundary on actual relative tensor products. -/

open CategoryTheory CatLib
open CatLib.PicardModule CatLib.PicardClasses
universe u
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C] (nd : IsMugerNondegenerate C)
    (M N : PicardModule k C)

example : (regular.{u+1,u} k C).carrier = C := rfl

example : nondegenerateBoundaryIso k C nd (regular.{u+1,u} k C).cls = 1 := by
  rw [regular_class.{u+1,u}, map_one]

example : RelativeDeligneTensorProduct.{u,u+1} (C := C) (M := M.morita.carrier)
    (N := N.morita.carrier) (P := (M.product N).morita.carrier) k :=
  (M.productTensor N).toRelativeDeligneTensorProduct

example : nondegenerateBoundaryIso k C nd (M.product N).cls =
    nondegenerateBoundaryIso k C nd M.cls * nondegenerateBoundaryIso k C nd N.cls := by
  rw [product_class, map_mul]
