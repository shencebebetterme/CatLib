/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:46:01 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Bending
public import CatLib.TwoCategory.StateSum.Pivotal.Planar

/-! # Right mates for object duality

The cap and its inverse bend, used to form `f#` in Douglas–Reutter,
Proposition 2.2.9. All three constructions act on arbitrary coupons.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X A Y D : B}

/-- Close with the evaluation of `X`, taking `g` to `(X ⊗ g) ≫ ev`. -/
abbrev cap (d : G.DualPair X A) (D : B) : (D ⟶ A) ⥤ (G.obj X D ⟶ G.unit) :=
  (leftTensor G X).mapFunctor D A ⋙ postcomp _ d.ev

/-- Bend a strand `t : X ⊗ D ⟶ I` to `D ⟶ A` with `coev : I ⟶ A ⊗ X`. -/
abbrev uncap (d : G.DualPair X A) (D : B) : (G.obj X D ⟶ G.unit) ⥤ (D ⟶ A) :=
  (leftTensor G A).mapFunctor (G.obj X D) G.unit ⋙
    postcomp _ (eqToHom (G.right_obj A)) ⋙
    precomp _ (eqToHom (G.left_obj D).symm ≫ G.R d.coev D ≫ G.α A X D)

/-- Right object mate `f# : D ⟶ A` of `f : X ⟶ Y` for right duals `A,D`.
First cap `f ⊗ D` with `e.ev` and then bend the input with `d.coev`. -/
abbrev objectMate (d : G.DualPair X A) (e : G.DualPair Y D) : (X ⟶ Y) ⥤ (D ⟶ A) :=
  (rightTensor G D).mapFunctor X Y ⋙ postcomp _ e.ev ⋙ uncap d D

/-- The mate of the identity is the second cusp with its orientation reversed. -/
def objectMate_id (d : G.DualPair X A) : (objectMate d d).obj (𝟙 X) ≅ 𝟙 A := by
  refine eqToIso ?_ ≪≫ d.zagIso.symm
  change (eqToHom (G.left_obj A).symm ≫ G.R d.coev A ≫ G.α A X A) ≫
      G.L A (G.R (𝟙 X) A ≫ d.ev) ≫ eqToHom (G.right_obj A) = _
  rw [show G.R (𝟙 X) A = 𝟙 _ from G.map_id_id X A, Category.id_comp,
    Category.assoc, Category.assoc]
  rfl

end CatLib.TwoCategory.StateSum
