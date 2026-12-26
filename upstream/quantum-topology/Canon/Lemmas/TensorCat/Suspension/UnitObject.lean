/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The regular module category, and the pairing of a module category with it.
-/
public import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
public import Canon.Lemmas.TensorCat.SemisimpleExact
public import Canon.TensorCat.LinearFunctor
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
/-! # The regular module category as a unit -/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A]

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

end TensorCat.Suspension

end
