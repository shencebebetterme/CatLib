/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Subquotients
public import CatLib.GroupTheory.AssociatorCocycle
public import CatLib.CategoryTheory.Monoidal.Unit
public import CatLib.CategoryTheory.Monoidal.InvertibleObjects
public import CatLib.TensorCategory.FiberFunctor

/-! # Generators of tensor categories -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Every object of `C` occurs as a subquotient of a finite biproduct of words in
the objects satisfying `P`. The empty word denotes the tensor unit. -/
def TensorGeneratedBy [HasZeroMorphisms C] [HasFiniteBiproducts C] (P : ObjectProperty C) : Prop :=
  ∀ X : C, ∃ (n : ℕ) (words : Fin n → List {Y : C // P Y}),
    IsSubquotientOf X (⨁ fun i ↦ (words i).foldr (fun Y A ↦ Y.val ⊗ A) (𝟙_ C))

end CatLib
