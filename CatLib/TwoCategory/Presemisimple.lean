/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:29:03 +08:00
-/
module

public import CatLib.TwoCategory.LocallyFiniteSemisimple
public import CatLib.TwoCategory.SimpleObjectClass
public import CatLib.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory

/-! # Finite presemisimple bicategories

Douglas–Reutter, Definitions 1.2.7–8. Every object has a finite decomposition
into simple objects. There is no requirement of a sum for every family or a
splitting for every condensation monad.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory

/-- Finite local semisimplicity, adjoints, decomposition of each object
and a finite family meeting all equivalence classes of simple objects. -/
class FinitePresemisimple (k : Type*) [Field k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] : Prop
    extends LocallyFiniteSemisimple k B, HasAdjoints B where
  decomposition : HasSimpleDecompositions B
  finiteSimples : FiniteSimpleObjects B

namespace FinitePresemisimple
variable {k : Type*} [Field k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    (h : FinitePresemisimple k B)

include h in
/-- Forget the field and both finiteness conditions. -/
theorem presemisimple : Bicategory.Presemisimple B where
  isLocallySemisimple := LocallyFiniteSemisimple.locallySemisimple k
  adjoints := h.toHasAdjoints
  decomposition := h.decomposition

include h in
theorem finite_equivalenceClasses : Finite (SimpleObjectClass B) :=
  SimpleObjectClass.finite h.finiteSimples

end FinitePresemisimple
end CatLib.TwoCategory
