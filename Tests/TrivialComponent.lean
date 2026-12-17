/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:25:25 +08:00
-/
import CatLib.TwoCategory.Local.TrivialComponent

/-! A rank-one component and the effect of an unpointed biequivalence. -/

namespace TrivialComponentTests
open CategoryTheory CatLib CatLib.TwoCategory
universe u
variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
  {k : Type u} [Field k] [IsAlgClosed k]

example (e : Biequivalence B (TwoVect.{u,u+1} k)) : Connected B :=
  connected_of_biequivalence_twoVect e

variable [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [HasAdjoints B]
  {X Y : B} [SimpleObject X] [SimpleObject Y] (hr : Subsingleton (SimpleClass (X ⟶ X)))

include k hr

example (h : Linked X Y) : Nonempty (Bicategory.Equivalence X Y) :=
  Linked.equivalent_of_rank_one k h hr

example : Linked X Y ↔ Nonempty (Bicategory.Equivalence X Y) :=
  Linked.iff_equivalent_of_rank_one k hr

example (h : Connected B) : FiniteSimpleObjects B :=
  h.finiteSimpleObjects_of_rank_one k X hr

#print axioms unitMate
#print axioms unitMate_id
#print axioms unit_spans
#print axioms unit_isIso_of_rank_one
#print axioms counit_isIso_of_unit_isIso
#print axioms equivalenceOfSimple
#print axioms Linked.equivalent_of_rank_one
#print axioms Linked.iff_equivalent_of_rank_one
#print axioms Connected.finiteSimpleObjects_of_rank_one
#print axioms Biequivalence.linked_iff
#print axioms Biequivalence.simpleObject_iff
#print axioms Biequivalence.connected_of_target
#print axioms connected_of_biequivalence_twoVect

end TrivialComponentTests
