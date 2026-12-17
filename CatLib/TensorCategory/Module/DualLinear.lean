/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:29:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctorLinear
public import CatLib.CategoryTheory.Monoidal.OppositeLinear

/-! # Linear tensor product in the dual category

Composition of right-exact linear endofunctors is bilinear on equivariant
transformations. The dual tensor order is ordinary function composition.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
  [Abelian M] [Linear k M] [MonoidalLeftAction C M] [∀ X : C, (actionLeft M X).Additive]

instance : MonoidalPreadditive (RightExactModuleFunctor C M M k) where
  whiskerLeft_zero {X Y Z} := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl
  zero_whiskerRight {X Y Z} := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let : PreservesFiniteColimits X.obj.toFunctor := X.property.1
    exact X.obj.toFunctor.map_zero _ _
  whiskerLeft_add f g := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl
  add_whiskerRight {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let : PreservesFiniteColimits X.obj.toFunctor := X.property.1
    let := Abelian.hasFiniteBiproducts (C := M)
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts X.obj.toFunctor
    let := X.obj.toFunctor.additive_of_preservesBinaryBiproducts
    exact X.obj.toFunctor.map_add (f := f.hom.hom.app m) (g := g.hom.hom.app m)

instance [∀ X : C, (actionLeft M X).Linear k] : MonoidalLinear k (RightExactModuleFunctor C M M k) where
  whiskerLeft_smul X _ _ r f := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl
  smul_whiskerRight r _ _ f X := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let : X.obj.toFunctor.Linear k := X.property.2
    exact X.obj.toFunctor.map_smul r (f.hom.hom.app m)

end CatLib
