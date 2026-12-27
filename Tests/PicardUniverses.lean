/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:54:52 +08:00
-/
import CatLib.TensorCategory.Center.PicardUnit
import CatLib.TensorCategory.Center.NondegeneratePicard

/-! The Picard comparison for same-universe and arbitrarily sized object models. -/

open CategoryTheory CatLib
open CatLib.PicardModule CatLib.PicardClasses
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable (k : Type u) [Field k] [IsAlgClosed k]

section
variable (C : Type u) [Category.{u} C] [FiniteTensorCategory k C] [BraidedCategory C]
    (nd : IsMugerNondegenerate C)

example : (regular.{u,u} k C).carrier = C := rfl

example : nondegenerateBoundaryIso k C nd (regular.{u,u} k C).cls = 1 := by
  rw [regular_class.{u,u}, map_one]
end

section
variable (C : Type v) [Category.{u} C] [FiniteTensorCategory k C] [BraidedCategory C]
    (nd : IsMugerNondegenerate C) (M N : PicardModule k C)

example : BimoduleCategoryEquivalence C C (regularRepresentative k C).morita.carrier C :=
  regularRepresentative_equivalence k C

example : nondegenerateBoundaryIso k C nd (regularRepresentative k C).cls = 1 := by
  rw [regularRepresentative_class, map_one]

example : RelativeDeligneTensorProduct.{u,max v u} (C := C) (M := M.morita.carrier)
    (N := N.morita.carrier) (P := (M.product N).morita.carrier) k :=
  (M.productTensor N).toRelativeDeligneTensorProduct

example : nondegenerateBoundaryIso k C nd (M.product N).cls =
    nondegenerateBoundaryIso k C nd M.cls * nondegenerateBoundaryIso k C nd N.cls := by
  rw [product_class, map_mul]
end
