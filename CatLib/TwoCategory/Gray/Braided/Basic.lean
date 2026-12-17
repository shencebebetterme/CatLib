/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:00 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Coherence

/-! # Braided and unit-normalized Gray monoids

The four higher axioms are those of a braiding on a monoidal bicategory,
specialized to a Gray monoid. Gurski (https://arxiv.org/abs/1102.0981),
p. 16, additionally normalizes the crossings and the hexagons at the
unit for braided monoidal 2-categories. We record these extra equations
on the positive crossing and the two hexagons separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

/-- A braiding on a Gray monoid in the monoidal bicategory convention. -/
structure Braiding (G : MonoidStructure B) where
  /-- The pseudonatural equivalence `XY ≃ YX`. -/
  crossing : CrossingEquivalence G
  /-- The invertible modifications for `X|YZ` and `XY|Z`. -/
  hex : crossing.forward.Hexagons
  /-- The four coherence equations. -/
  coherent : hex.Coherent

namespace Braiding
variable (b : Braiding G)

/-- The underlying pseudonatural transformation of a braiding. -/
abbrev braid : Crossing G := b.crossing.forward

/-- A braiding gives an equivalence `XY ≃ YX` for every pair of objects. -/
def component (X Y : B) : Bicategory.Equivalence (G.obj X Y) (G.obj Y X) :=
  b.crossing.component X Y

/-- Pseudonaturality on two simultaneous 1-cells. -/
def naturality {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    G.map f g ≫ (b.component X' Y').hom ≅ (b.component X Y).hom ≫ G.map g f :=
  b.braid.slide f g

/-- The Yang–Baxter 2-isomorphism `σ₁ σ₂ σ₁ ≅ σ₂ σ₁ σ₂`. -/
def yangBaxter (X Y Z : B) :
    Crossing.Hexagons.word121 b.braid X Y Z ≅ Crossing.Hexagons.word212 b.braid X Y Z :=
  b.hex.yangBaxterR X Y Z

/-- Either hexagon computes the same Yang–Baxter 2-isomorphism. -/
theorem yangBaxter_eq (X Y Z : B) : b.yangBaxter X Y Z = b.hex.yangBaxterS X Y Z :=
  b.coherent.breen X Y Z

/-- Extra normalization of the forward braiding and both hexagons at the unit. -/
structure UnitNormalized : Prop where
  left (X : B) : b.braid.atPair G.unit X = eqToHom ((G.left_obj X).trans (G.right_obj X).symm)
  right (X : B) : b.braid.atPair X G.unit = eqToHom ((G.right_obj X).trans (G.left_obj X).symm)
  R₁ (X Y : B) : IsIdentity (b.hex.R G.unit X Y)
  R₂ (X Y : B) : IsIdentity (b.hex.R X G.unit Y)
  R₃ (X Y : B) : IsIdentity (b.hex.R X Y G.unit)
  S₁ (X Y : B) : IsIdentity (b.hex.S G.unit X Y)
  S₂ (X Y : B) : IsIdentity (b.hex.S X G.unit Y)
  S₃ (X Y : B) : IsIdentity (b.hex.S X Y G.unit)

end Braiding
end CatLib.TwoCategory.Gray
