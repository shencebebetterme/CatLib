/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:36:07 +08:00
-/
import CatLib.TwoCategory.Comparison

/-! # Clients of the reconstruction pseudofunctor -/

open CategoryTheory Bicategory CatLib CatLib.TwoCategory
noncomputable section
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] (G : B) {X Y Z : B}
variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

example (X : B) : (Comparison.obj G k X).carrier = (G ⟶ X) := rfl

example (a : G ⟶ G) (m : G ⟶ X) :
    (Comparison.obj G k X).action.actionObj a m = a ≫ m := rfl

example (f : X ⟶ Y) (m : G ⟶ X) :
    ((Comparison.onHom G k X Y).obj f).obj.toFunctor.obj m = m ≫ f := rfl

example (X Y : B) : (Comparison.onHom G k X Y).Linear k := inferInstance

example {f g : X ⟶ Y} (η : f ⟶ g) (m : G ⟶ X) :
    ((Comparison.pseudofunctor G k).map₂ η).hom.hom.app m = m ◁ η := rfl

example (f : X ⟶ Y) (g : Y ⟶ Z) (m : G ⟶ X) :
    ((Comparison.pseudofunctor G k).mapComp f g).hom.hom.hom.app m = (α_ m f g).inv := rfl

example [HasAdjoints B] :
    letI := endMultifusion k G
    Pseudofunctor B (ModCat.{w,v} k (EndMonoidal G)) := Comparison.pseudofunctor G k

example [HasAdjoints B] (Y : B) :
    ((Comparison.pseudofunctor G k).mapFunctor G Y).IsEquivalence :=
  Comparison.onHom_from_base_isEquivalence G k Y

#print axioms Comparison.action
#print axioms Comparison.moduleFunctor
#print axioms Comparison.transformation
#print axioms Comparison.linearAction
#print axioms Comparison.obj
#print axioms Comparison.onHom
#print axioms Comparison.onHom_linear
#print axioms Comparison.unitIso
#print axioms Comparison.compIso
#print axioms Comparison.pseudofunctor
#print axioms Comparison.onHom_from_base_isEquivalence
