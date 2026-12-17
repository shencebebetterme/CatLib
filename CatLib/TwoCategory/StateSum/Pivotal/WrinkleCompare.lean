/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:56:28 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WrinkleFaithful
public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMate

/-! # The right and left descriptions of the wrinkle dual

Bend around a positive evaluation or around the negative coevaluation.
The fold-adjoint identification C5 gives the same endomorphism of the
identity on the dual object.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray Decorated
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X D : B}

/-- The right object mate, transported to the identity by the cusp,
carries a coupon from the first to the second side of an evaluation. -/
theorem objectMate_cap (d : G.DualPair X D) (z : 𝟙 X ⟶ 𝟙 X) :
    sourceAction (mapRegion (leftTensor G X)
        ((objectMate_id d).inv ≫ (objectMate d d).map z ≫ (objectMate_id d).hom)) d.ev =
      sourceAction (mapRegion (rightTensor G D) z) d.ev := by
  have h : mk ((objectMate_id d).inv ≫ (objectMate d d).map z ≫ (objectMate_id d).hom)
      = mk ((objectMate d d).map z) :=
    eq_of_iso (objectMate_id d).symm (by simp)
  apply source_ext
  erw [source_map (leftTensor G X) d.ev _, source_map (rightTensor G D) d.ev z, h,
    push_mk, push_mk, plain, seq_mk, seq_mk]
  simp only [whiskerLeft_id, Category.comp_id]
  exact eq_of_iso ((objectMate_ev d d).app (𝟙 X)) ((objectMate_ev d d).hom.naturality z)

/-- C5 identifies the cusp-conjugated identity mate with the wrinkle
dual of Douglas–Reutter, Proposition 2.2.9. -/
theorem Surface.FoldAdjoints.wrinkle_compare {S : Surface G} (d : S.FoldAdjoints)
    (z : 𝟙 X ⟶ 𝟙 X) :
    (objectMate_id (S.positive X)).inv ≫ (objectMate (S.positive X) (S.positive X)).map z ≫
      (objectMate_id (S.positive X)).hom = wrinkle (S.negative X) z := by
  apply wrinkle_of_slide
  exact targetAction_of_sourceAction (S.planar.dual (S.positive X).ev).out
    (d.positive X) _ _ (objectMate_cap (S.positive X) z)

end CatLib.TwoCategory.StateSum
