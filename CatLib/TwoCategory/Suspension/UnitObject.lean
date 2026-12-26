/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
/-
The regular module category, and the pairing of a module category with it.
-/
public import CatLib.TensorCategory.Module.SemisimpleCat.Linear
public import CatLib.CategoryTheory.Linear.Exact
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
open CatLib
/-! # The regular module category as a unit -/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CatLib.TensorCategory.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [AdmitsFiniteAbelian k A]
  [HasSimpleBiproducts A]

variable (k A) in
/-- The category `A` acted on from the right by its tensor product. -/
@[reducible]
def regular : SemisimpleModuleCat.{v, u} k A where
  carrier := A
  action := selRightfAction A
  isLinearRightAction :=
    { add_actionHomLeft := fun f g a =>
        MonoidalPreadditive.add_whiskerRight (f := f) (g := g) (X := a)
      smul_actionHomLeft := fun c _ _ f a => MonoidalLinear.smul_whiskerRight c f a
      actionHomRight_add := fun m _ _ f g =>
        MonoidalPreadditive.whiskerLeft_add (f := f) (g := g) (X := m)
      actionHomRight_smul := fun c m _ _ f => MonoidalLinear.whiskerLeft_smul m c f }

end CatLib.TensorCategory.Suspension

end
