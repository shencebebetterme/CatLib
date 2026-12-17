/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:46:43 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.FoldRotation
public import CatLib.TwoCategory.StateSum.Pivotal.Bending

/-! # The wrinkle dual of an identity-strand coupon

Douglas–Reutter, proof of Proposition 2.2.9. Insert `z` on the
coevaluation, bend the resulting endomorphism around the evaluation,
and conjugate by the cusp.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {X D : B}

/-- The wrinkle dual `z⁺ : 𝟙 D ⟶ 𝟙 D` of `z : 𝟙 X ⟶ 𝟙 X` for
`d.coev : G.unit ⟶ G.obj X D`. -/
def wrinkle (d : G.DualPair D X) (z : 𝟙 X ⟶ 𝟙 X) : 𝟙 D ⟶ 𝟙 D :=
  d.zigIso.inv ≫ (unfoldBend d D).map
    (targetAction d.coev (mapRegion (rightTensor G D) z)) ≫ d.zigIso.hom

@[simp] theorem wrinkle_id (d : G.DualPair D X) : wrinkle d (𝟙 (𝟙 X)) = 𝟙 (𝟙 D) := by
  unfold wrinkle
  erw [mapRegion_id, targetAction_id, (unfoldBend d D).map_id d.coev, Category.id_comp]
  exact d.zigIso.inv_hom_id

end CatLib.TwoCategory.StateSum
