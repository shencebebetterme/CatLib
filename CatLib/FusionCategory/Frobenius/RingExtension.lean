/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:02:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalScalarExtension

/-! # Specialization of a scalar extension at a rational point

The functor specializes coefficients on Hom spaces. Its object part
forgets the one-object category factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RingExtension
open CategoryTheory MonoidalCategory LinearTensorProduct
open scoped TensorProduct ScalarExtension
set_option backward.isDefEq.respectTransparency false

abbrev ofObj (k L : Type*) {C : Type*} (X : C) : ScalarExtension k L C :=
  ⟨SingleObj.star L, X⟩

section
variable (k : Type*) [Field k] (L : Type*) [CommRing L] [Algebra k L]
    (C : Type*) [Category* C] [Preadditive C] [Linear k C]

@[instance_reducible] def linear : Linear L (ScalarExtension k L C) := ScalarExtension.linear

attribute [local instance] linear

theorem monoidalLinear [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    MonoidalLinear L (ScalarExtension k L C) := ScalarExtension.monoidalLinear
end

end CatLib.Frobenius.RingExtension
