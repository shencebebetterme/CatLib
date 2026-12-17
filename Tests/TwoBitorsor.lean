/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:10:58 +08:00
-/
import CatLib.TwoCategory.Center.Balanced

/-! # A pointed bitorsor transports the full scalar center -/

noncomputable section
open CategoryTheory Bicategory
open CatLib.TwoCategory CatLib.TwoCategory.HigherCenter

variable {G H K P : Type*} [Group G] [Group H] [AddCommGroup K]
    (B : Bitorsor G H P) (p q : P) {X X' Y Y' : Z₁ G K}

example (e : G ≃* H) : (Bitorsor.ofIso e).iso 1 = e := Bitorsor.ofIso_iso e

example (g : G) : B.R p (B.iso p g) = B.L p g := B.iso_spec p g

example (D : Type*) : (G → D) ≃ Bitorsor.Balanced B.R D := B.leftBalanced p D
example (D : Type*) : (H → D) ≃ Bitorsor.Balanced B.L D := B.rightBalanced p D

example : Biequivalence (Z₁ G K) (Z₁ H K) := B.centers p K

example : (B.centers p K).functor.comp (transport (B.iso p).symm K) = Pseudofunctor.id _ :=
  transport_inverse _ _

example (X : Z₁ G K) (a b : H) :
    ((B.centers p K).functor.obj X).cell () () () a b =
      X.cell () () () ((B.iso p).symm a) ((B.iso p).symm b) :=
  transport_cell _ _ _ _

example (X Y : Z₁ G K) :
    (B.centers p K).functor.map (cross X Y) ≫ eqToHom (transport_product (B.iso p) Y X) =
      eqToHom (transport_product (B.iso p) X Y) ≫
        cross ((B.centers p K).functor.obj X) ((B.centers p K).functor.obj Y) :=
  transport_cross _ _ _

example (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq ((B.centers p K).functor.map₂Iso (positive.slide f g))
      (positive.slide ((B.centers p K).functor.map f) ((B.centers p K).functor.map g)) :=
  transport_slide_heq _ _ _

example : Pseudofunctor.StrongTrans (B.centers p K).functor (B.centers q K).functor :=
  B.move p q K

example (X : Z₁ G K) :
    Bicategory.Equivalence ((B.centers p K).functor.obj X) ((B.centers q K).functor.obj X) :=
  B.moveEquivalence p q X

#print axioms Bitorsor.ofIso_iso
#print axioms Bitorsor.centers_opposite
#print axioms Bitorsor.balanced_iff
#print axioms Bitorsor.balanced_iff_rev
#print axioms Bitorsor.leftBalanced
#print axioms Bitorsor.rightBalanced
#print axioms Bitorsor.left_equivariant
#print axioms Bitorsor.right_equivariant
#print axioms Bitorsor.iso
#print axioms transport_inverse
#print axioms transport_unit
#print axioms transport_tensor
#print axioms transport_isBiequivalence
#print axioms transport_cross
#print axioms transport_cross_reverse
#print axioms transport_slide_heq
#print axioms transport_slide_reverse
#print axioms Bitorsor.centers
#print axioms Bitorsor.move
#print axioms Bitorsor.moveEquivalence
