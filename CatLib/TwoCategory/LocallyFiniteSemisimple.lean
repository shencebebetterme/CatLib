/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:22:27 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.Linear.Additive
public import CatLib.CategoryTheory.Semisimple.RegularGenerators

/-! # Local finite semisimplicity

Use a Schur decomposition on each hom category. This makes the criterion
independent of the choice of abelian structures. In an abelian hom category
we recover the finite abelian and simple biproduct properties separately.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory

/-- Whiskering on either side is linear and all hom categories are finite
semisimple. No global finiteness of objects or choice of kernels is required. -/
class LocallyFiniteSemisimple (k : Type*) [Field k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] : Prop
    extends LocallyLinear k B where
  homSemisimple (X Y : B) : Linear.IsFiniteSemisimple k (X ⟶ Y)

variable {B : Type*} [Bicategory B]

namespace LocallyFiniteSemisimple

section Additive
variable [∀ X Y : B, Preadditive (X ⟶ Y)]
variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

theorem bicategoryLocallyLinear : Bicategory.LocallyFiniteLinear k B where
  homFinite X Y := (homSemisimple (k := k) X Y).finiteDimensional_hom
  toLocallyLinear := inferInstance

include k in
theorem locallySemisimple : Bicategory.IsLocallySemisimple B where
  homBiproducts X Y := (homSemisimple (k := k) X Y).toHasFiniteBiproducts
  isSemisimpleCategory X Y := (homSemisimple (k := k) X Y).toIsSemisimpleCategory

end Additive

section Abelian
variable [∀ X Y : B, Abelian (X ⟶ Y)]
variable {k : Type*} [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- Check the criterion with any given abelian structures. -/
theorem of_finiteAbelian [LocallyLinear k B]
    (fin : ∀ X Y : B, FiniteAbelianCategory k (X ⟶ Y))
    (ss : ∀ {X Y : B} (f : X ⟶ Y), IsFiniteSemisimple f) :
    LocallyFiniteSemisimple k B where
  homSemisimple X Y := by
    have := fin X Y
    exact Linear.IsFiniteSemisimple.of_finiteAbelian k _ ss

variable [LocallyFiniteSemisimple k B]

theorem finite (X Y : B) : FiniteAbelianCategory k (X ⟶ Y) :=
  (homSemisimple (k := k) X Y).admitsFiniteAbelian.laws

include k in
theorem semisimple {X Y : B} (f : X ⟶ Y) : IsFiniteSemisimple f := by
  have := homSemisimple (k := k) X Y
  exact (hasSimpleBiproduct_iff f).mp (HasSimpleBiproducts.decompose f)

end Abelian
end LocallyFiniteSemisimple

end CatLib.TwoCategory
