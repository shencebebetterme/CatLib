/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:11:26 +08:00
-/
module

public import CatLib.TwoCategory.Biequivalence
public import CatLib.TwoCategory.Semisimple

/-! # Transport of hom categories and simple objects along object equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {P Q : B}

/-- Postcomposition with an object equivalence is a local equivalence. -/
def postcompEquivalence (e : Bicategory.Equivalence P Q) (Z : B) :
    CategoryTheory.Equivalence (Z ⟶ P) (Z ⟶ Q) :=
  CategoryTheory.Equivalence.mk (postcomp Z e.hom) (postcomp Z e.inv)
    ((rightUnitorNatIso Z P).symm ≪≫ (postcomposing Z P P).mapIso e.unit ≪≫
      (associatorNatIsoLeft Z e.hom e.inv).symm)
    (associatorNatIsoLeft Z e.inv e.hom ≪≫ (postcomposing Z Q Q).mapIso e.counit ≪≫
      rightUnitorNatIso Z Q)

/-- Precomposition with the inverse equivalence is a local equivalence. -/
def precompInvEquivalence (e : Bicategory.Equivalence P Q) (Z : B) :
    CategoryTheory.Equivalence (P ⟶ Z) (Q ⟶ Z) :=
  CategoryTheory.Equivalence.mk (precomp Z e.inv) (precomp Z e.hom)
    ((leftUnitorNatIso P Z).symm ≪≫ (precomposing P P Z).mapIso e.unit ≪≫
      associatorNatIsoRight e.hom e.inv Z)
    ((associatorNatIsoRight e.inv e.hom Z).symm ≪≫ (precomposing Q Q Z).mapIso e.counit ≪≫
      leftUnitorNatIso Q Z)

/-- Object simplicity is invariant under bicategorical equivalence.
The images of the two identities in `X ⟶ Y` are related by the unitors. -/
theorem simpleObject_iff_of_equivalence {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] {X Y : B} (e : Bicategory.Equivalence X Y) :
    SimpleObject X ↔ SimpleObject Y :=
  (simple_obj_iff (postcompEquivalence e X).functor (𝟙 X)).symm.trans
    ((Simple.iff_of_iso (Bicategory.leftUnitor e.hom ≪≫ (Bicategory.rightUnitor e.hom).symm)).trans
      (simple_obj_iff (precompInvEquivalence (reverse e) Y).functor (𝟙 Y)))

end CatLib.TwoCategory
