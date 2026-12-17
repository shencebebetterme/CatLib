/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:24 +08:00
-/
import CatLib.TwoCategory.Local.Gray.Equivalence

/-! Regression tests for local adjoints and equivalences of local modules. -/

namespace CatLib.TwoCategory.Gray.Algebra.Tests
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {A : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}
    {M N : LocalModule k}

example {F : M.base ⟶ N.base} {H : N.base ⟶ M.base} (a : Bicategory.Adjunction F H) :
    LocalModule.maps M N F ↔ LocalModule.maps N M H :=
  Module.compatible_adjunction a M.holonomy N.holonomy

example {F : M ⟶ N} {H : N ⟶ M} (a : Bicategory.Adjunction F.obj H.obj) :
    (LocalModule.liftAdjunction (F := F) (H := H) a).unit.hom = a.unit := rfl

example (F : M ⟶ N) {H : N.base ⟶ M.base} (a : Bicategory.Adjunction F.obj H) :
    (LocalModule.liftRight F a).1.obj = H := rfl

example (F : M ⟶ N) {H : N.base ⟶ M.base} (a : Bicategory.Adjunction H F.obj) :
    (LocalModule.liftLeft F a).1.obj = H := rfl

example [HasAdjoints S.Module] : HasAdjoints (LocalModule k) := inferInstance

example (e : Bicategory.Equivalence M.base N.base) (h : LocalModule.maps M N e.hom) :
    (LocalModule.liftEquivalence M N e h).inv.obj = e.inv := rfl

example (e : Bicategory.Equivalence M.base N.base) (h : LocalModule.maps M N e.hom) :
    (LocalModule.liftEquivalence M N e h).counit.hom.hom = e.counit.hom := rfl

example (F : M ⟶ N) :
    (∃ e : Bicategory.Equivalence M N, e.hom = F) ↔
      ∃ e : Bicategory.Equivalence M.base N.base, e.hom = F.obj :=
  LocalModule.isEquivalence_iff M N F

#print axioms Square.mate_of_unit
#print axioms Square.mate_iff
#print axioms Module.act_mate
#print axioms Module.around_mate
#print axioms Module.compatible_adjunction
#print axioms LocalModule.liftRight
#print axioms LocalModule.liftLeft
#print axioms LocalModule.liftAdjunction
#print axioms LocalModule.liftEquivalence
#print axioms LocalModule.equivalenceEquiv
#print axioms LocalModule.isEquivalence_iff

end CatLib.TwoCategory.Gray.Algebra.Tests
