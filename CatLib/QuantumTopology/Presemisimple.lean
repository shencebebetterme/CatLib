/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:29:03 +08:00
-/
module

public import CatLib.QuantumTopology.Semisimple
public import CatLib.TwoCategory.ObjectEquivalence
public import CatLib.TwoCategory.Prefusion
public import CatLib.TwoCategory.SimpleInclusion
public import CatLib.TwoCategory.SummandInclusion
public import CatLib.CategoryTheory.Bicategory.Presemisimple.SimpleIdentity

/-! # From decompositions to Douglas–Reutter presemisimplicity

CatLib tests a simple object by its identity arrow. The subobject
definition tests all representably fully faithful arrows into the object.
A nonzero inclusion of a simple summand suffices for the reverse direction.
Neither the comparison nor the biproduct calculation needs strictness.
-/

public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

namespace FinitePresemisimple
variable [FinitePresemisimple k B]

include k in
/-- Forget the local and global finiteness conditions. -/
theorem presemisimple : Bicategory.Presemisimple B where
  isLocallySemisimple :=
    { LocallyAdditive.toIsLocallyAdditive (B := B) with
      isSemisimpleCategory := fun X Y =>
        (LocallyFiniteSemisimple.homSemisimple k X Y).toIsSemisimpleCategory }
  adjoints := inferInstance
  decomposition := decomposition (k := k)

include k in
theorem isSimple_iff (X : B) : Bicategory.IsSimple X ↔ SimpleObject X :=
  (presemisimple k).isSimple_iff X

end FinitePresemisimple
end CatLib.TwoCategory
