/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.FusionCategory.Unitarity.Linear
public import CatLib.TensorCategory.ModuleCategory
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section
open CatLib
/-! # A fusion subcategory of a unitary fusion category is a unitary fusion category -/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

open DaggerCategory

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal]

/-- A monoid object of `C` whose underlying object lies in a monoidal class `P` is a monoid
object of the full subcategory on `P`, with the same unit and multiplication. -/
@[reducible]
def monObjFullSubcategory (a : C) [MonObj a] (ha : P a) :
    MonObj (⟨a, ha⟩ : P.FullSubcategory) where
  one := ObjectProperty.homMk (MonObj.one : 𝟙_ C ⟶ a)
  mul := ObjectProperty.homMk (MonObj.mul : a ⊗ a ⟶ a)
  one_mul := by
    ext
    exact MonObj.one_mul a
  mul_one := by
    ext
    exact MonObj.mul_one a
  mul_assoc := by
    ext
    exact MonObj.mul_assoc a

end Algebra

section Finrank

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (P : ObjectProperty C)

/-- The morphisms between two objects of a full subcategory form a space of the same dimension
as the morphisms between the underlying objects. -/
theorem finrank_hom_fullSubcategory (X Y : P.FullSubcategory) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (X.obj ⟶ Y.obj) :=
  (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := Y)).finrank_eq

end Finrank

end CatLib.TensorCategory
