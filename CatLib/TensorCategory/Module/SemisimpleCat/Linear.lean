/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Module.SemisimpleCat
public import CatLib.TensorCategory.Module.ModuleFunctorLinear
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

@[expose] public section
/-! # The linear structure of the categories of module functors between semisimple module categories -/

universe v u w v₁ u₁

namespace CategoryTheory.SemisimpleModuleCat

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {M N : SemisimpleModuleCat.{v, u} k A}

open MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

local instance actionAdditive (N : SemisimpleModuleCat.{v, u} k A) (c : Aᴹᵒᵖ) :
    (MonoidalLeftAction.actionLeft N.carrier c).Additive where
  map_add {_ _ f g} := IsLinearRightAction.add_actionHomLeft (A := A) (k := k) f g c.unmop

local instance actionLinear (N : SemisimpleModuleCat.{v, u} k A) (c : Aᴹᵒᵖ) :
    (MonoidalLeftAction.actionLeft N.carrier c).Linear k where
  map_smul f r := IsLinearRightAction.smul_actionHomLeft (A := A) r f c.unmop

/-- Take the additive structure of the full subcategory of module functors. -/
instance homPreadditive (M N : SemisimpleModuleCat.{v, u} k A) : Preadditive (M ⟶ N) :=
  inferInstanceAs (Preadditive (RightModuleFunctor k A M.carrier N.carrier))

/-- Scalars on the same full subcategory act pointwise. -/
instance homLinear (M N : SemisimpleModuleCat.{v, u} k A) : Linear k (M ⟶ N) :=
  inferInstanceAs (Linear k (RightModuleFunctor k A M.carrier N.carrier))

/-- The zero transformation is a module transformation. -/
theorem isRightLinear_zero (F G : M ⟶ N) :
    NatTrans.IsRightLinear A (0 : F.functor ⟶ G.functor) :=
  RightModuleFunctor.isRightLinear (0 : F ⟶ G)

/-- A sum of module transformations is a module transformation. -/
theorem isRightLinear_add {F G : M ⟶ N} {η θ : F.functor ⟶ G.functor}
    (hη : NatTrans.IsRightLinear A η) (hθ : NatTrans.IsRightLinear A θ) :
    NatTrans.IsRightLinear A (η + θ) :=
  RightModuleFunctor.isRightLinear
    (RightModuleFunctor.homMk η hη + RightModuleFunctor.homMk θ hθ : F ⟶ G)

/-- A scalar multiple of a module transformation is a module transformation. -/
theorem isRightLinear_smul {F G : M ⟶ N} (r : k) {η : F.functor ⟶ G.functor}
    (hη : NatTrans.IsRightLinear A η) : NatTrans.IsRightLinear A (r • η) :=
  RightModuleFunctor.isRightLinear (r • RightModuleFunctor.homMk η hη : F ⟶ G)

end CategoryTheory.SemisimpleModuleCat
