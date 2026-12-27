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

/-- Object simplicity is invariant under bicategorical equivalence.
The images of the two identities in `X ⟶ Y` are related by the unitors. -/
theorem simpleObject_iff_of_equivalence {B : Type*} [Bicategory B]
    [∀ X Y : B, Limits.HasZeroMorphisms (X ⟶ Y)] {X Y : B} (e : Bicategory.Equivalence X Y) :
    SimpleObject X ↔ SimpleObject Y :=
  (simple_obj_iff (postcompEquivalence e X).functor (𝟙 X)).symm.trans
    ((Simple.iff_of_iso (Bicategory.leftUnitor e.hom ≪≫ (Bicategory.rightUnitor e.hom).symm)).trans
      (simple_obj_iff (precompInvEquivalence (reverse e) Y).functor (𝟙 Y)))

end CatLib.TwoCategory
