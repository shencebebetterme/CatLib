/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:42:57 +08:00
-/
import CatLib.TwoCategory.Suspension.ModuleProduct

/-! # Relative products of finite semisimple module categories -/

open CategoryTheory CatLib CatLib.TwoCategory SemisimpleModuleCat
universe v u w vD uD
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [AdmitsMultifusion k C]

example (X Y : SemisimpleModuleCat.{v, max u v} k C) :
    ∃ Z : SemisimpleModuleCat.{v, max u v} k C,
      ∃ T : RelativeProduct.{v,u,w,vD,uD} X Y Z,
        ∀ x, Nonempty ((RelativeProduct.second T x).RightLinear C) :=
  exists_relativeProduct X Y

#print axioms IsSeparableAlgebraObject.tensor
#print axioms Bicategory.SeparableMonad.relativeProduct
#print axioms Suspension.exteriorLineator_naturality
#print axioms exists_relativeProduct
