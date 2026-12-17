/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:36:43 +08:00
-/
import CatLib.FusionCategory.Dimension.CategoricalJoin

open CategoryTheory CatLib CatLib.ClosedSimpleClasses
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (A B : ClosedSimpleClasses k C)

example : A.categoricalDim * B.categoricalDim = (A ⊔ B).categoricalDim * (A ⊓ B).categoricalDim :=
  A.categoricalDim_mul_eq_sup_mul_inf B

#print axioms CatLib.ClosedSimpleClasses.categoricalDim_mul_eq_sup_mul_inf
#print axioms CatLib.FusionCenter.categoricalDim_positiveImage
