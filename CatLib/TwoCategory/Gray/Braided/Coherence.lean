/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:50:57 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Hexagon

/-! # Four coherence equations for the braiding

The four axioms of Gurski (https://arxiv.org/abs/1102.0981), pp. 13–16,
are given as parallel pastings on three and four inputs. The mixed
equation explicitly uses the Gray interchanger on the two disjoint
crossings. The last equation compares two Yang–Baxter isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Crossing.Hexagons

variable {c : Crossing G} (h : c.Hexagons) (X Y Z W : B)

set_option maxHeartbeats 1200000

/-- Rebracket the source and target of a pasting by the strict tensor laws. -/
scoped macro "rebracket " i:term:max : term =>
  `(rebase $i (by align_wires) (by align_wires)
    (by (try simp only [expandR, expandS, MonoidStructure.α, MonoidStructure.L_comp,
      MonoidStructure.R_comp, MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc,
      eqToHom_trans]); align_wires)
    (by (try simp only [expandR, expandS, MonoidStructure.α, MonoidStructure.L_comp,
      MonoidStructure.R_comp, MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc,
      eqToHom_trans]); align_wires))

/-- Apply the right tensor functor to a 2-isomorphism. -/
abbrev onR {A C : B} {f g : A ⟶ C} (e : f ≅ g) (a : B) :
    G.R f a ≅ G.R g a := (G.tensoringRight a).map₂Iso e

/-- Apply the left tensor functor to a 2-isomorphism. -/
abbrev onL {A C : B} {f g : A ⟶ C} (a : B) (e : f ≅ g) :
    G.L a f ≅ G.L a g := (G.tensoringLeft a).map₂Iso e

/-- Fully expanded route from `X((YZ)W)` to `((YZ)W)X`. -/
abbrev pathR (c : Crossing G) (X Y Z W : B) :=
  eqToHom (G.assoc_obj X (G.obj Y Z) W).symm ≫ G.R (c.expandR X Y Z) W ≫
    G.α (G.obj Y Z) X W ≫ G.L (G.obj Y Z) (c.atPair X W) ≫
    eqToHom (G.assoc_obj (G.obj Y Z) W X).symm

/-- Expand `X|(YZ)W` by splitting off the last object first. -/
def splitLast : c.atPair X (G.obj (G.obj Y Z) W) ≅ pathR c X Y Z W := by
  unfold pathR
  exact h.R X (G.obj Y Z) W ≪≫ rebracket
    (whiskerRightIso (onR (G := G) (h.R X Y Z) W)
      (G.α (G.obj Y Z) X W ≫ G.L (G.obj Y Z) (c.atPair X W)))

/-- Expand `X|Y(ZW)` by splitting off the first object first. -/
def splitFirst : c.atPair X (G.obj (G.obj Y Z) W) ≅ pathR c X Y Z W := by
  unfold pathR
  exact rebracket (h.R X Y (G.obj Z W) ≪≫
    rebracket (whiskerLeftIso (G.R (c.atPair X Y) (G.obj Z W) ≫ G.α Y X (G.obj Z W))
      (onL (G := G) Y (h.R X Z W))) :
      c.atPair X (G.obj Y (G.obj Z W)) ≅
        eqToHom (G.assoc_obj X Y (G.obj Z W)).symm ≫ G.R (c.atPair X Y) (G.obj Z W) ≫
          G.α Y X (G.obj Z W) ≫ G.L Y (c.expandR X Z W) ≫ eqToHom (G.assoc_obj Y (G.obj Z W) X).symm)

/-- Fully expanded route from `((XY)Z)W` to `W((XY)Z)`. -/
abbrev pathS (c : Crossing G) (X Y Z W : B) :=
  G.α (G.obj X Y) Z W ≫ G.L (G.obj X Y) (c.atPair Z W) ≫
    eqToHom (G.assoc_obj (G.obj X Y) W Z).symm ≫ G.R (c.expandS X Y W) Z ≫
    G.α W (G.obj X Y) Z

/-- Expand `(XY)Z|W` by splitting off `Z`. -/
def underLast : c.atPair (G.obj (G.obj X Y) Z) W ≅ pathS c X Y Z W := by
  unfold pathS
  exact h.S (G.obj X Y) Z W ≪≫ rebracket
    (whiskerLeftIso (G.L (G.obj X Y) (c.atPair Z W) ≫
      eqToHom (G.assoc_obj (G.obj X Y) W Z).symm) (onR (G := G) (h.S X Y W) Z))

/-- Expand `X(YZ)|W` by splitting off `X`. -/
def underFirst : c.atPair (G.obj (G.obj X Y) Z) W ≅ pathS c X Y Z W := by
  unfold pathS
  exact rebracket (h.S X (G.obj Y Z) W ≪≫
    rebracket (whiskerRightIso (onL (G := G) X (h.S Y Z W))
      (eqToHom (G.assoc_obj X W (G.obj Y Z)).symm ≫ G.R (c.atPair X W) (G.obj Y Z))) :
      c.atPair (G.obj X (G.obj Y Z)) W ≅
        G.α X (G.obj Y Z) W ≫ G.L X (c.expandS Y Z W) ≫
          eqToHom (G.assoc_obj X W (G.obj Y Z)).symm ≫ G.R (c.atPair X W) (G.obj Y Z) ≫
          G.α W X (G.obj Y Z))

/-- The braid word `σ₁ σ₂ σ₁`. -/
abbrev word121 (c : Crossing G) (X Y Z : B) :=
  c.expandR X Y Z ≫ G.R (c.atPair Y Z) X

/-- The braid word `σ₂ σ₁ σ₂`. -/
abbrev word212 (c : Crossing G) (X Y Z : B) :=
  G.L X (c.atPair Y Z) ≫ c.expandR X Z Y

/-- Yang–Baxter by naturality in the second input. -/
def yangBaxterR : word121 c X Y Z ≅ word212 c X Y Z :=
  whiskerRightIso (h.R X Y Z).symm (G.R (c.atPair Y Z) X) ≪≫
    (c.slide (𝟙 X) (c.atPair Y Z)).symm ≪≫ whiskerLeftIso (G.L X (c.atPair Y Z)) (h.R X Z Y)

/-- Yang–Baxter by naturality in the first input. -/
def yangBaxterS : word121 c X Y Z ≅ word212 c X Y Z := by
  unfold word121 word212
  exact rebracket (whiskerLeftIso (G.R (c.atPair X Y) Z) (h.S Y X Z).symm ≪≫
    c.slide (c.atPair X Y) (𝟙 Z) ≪≫ whiskerRightIso (h.S X Y Z) (G.L Z (c.atPair X Y)))

/-- A crossing in the middle two slots `(XY)(ZW) ⟶ (XZ)(YW)`. -/
abbrev middle (c : Crossing G) (X Y Z W : B) :=
  G.α X Y (G.obj Z W) ≫ G.L X (eqToHom (G.assoc_obj Y Z W).symm) ≫
    G.L X (G.R (c.atPair Y Z) W) ≫ G.L X (G.α Z Y W) ≫ eqToHom (G.assoc_obj X Z (G.obj Y W)).symm

/-- Paste two 2-isomorphisms with a connecting 1-cell. -/
def span {A C D E : B} {f g : A ⟶ C} {u v : D ⟶ E}
    (p : f ≅ g) (w : C ⟶ D) (q : u ≅ v) : f ≫ w ≫ u ≅ g ≫ w ≫ v :=
  whiskerRightIso p (w ≫ u) ≪≫ whiskerLeftIso g (whiskerLeftIso w q)

/-- Expand `XY|ZW` by splitting the second block and then the first. -/
def mixedR : c.atPair (G.obj X Y) (G.obj Z W) ≅
    middle c X Y Z W ≫
      (G.R (c.atPair X Z) (G.obj Y W) ≫ G.L (G.obj Z X) (c.atPair Y W)) ≫
        middle c Z X W Y := by
  unfold middle
  exact h.R (G.obj X Y) Z W ≪≫ rebracket (span (onR (G := G) (h.S X Y Z) W)
    (G.α Z (G.obj X Y) W) (onL (G := G) Z (h.S X Y W)))

/-- Expand `XY|ZW` by splitting the first block and then the second. -/
def mixedS : c.atPair (G.obj X Y) (G.obj Z W) ≅
    middle c X Y Z W ≫
      (G.L (G.obj X Z) (c.atPair Y W) ≫ G.R (c.atPair X Z) (G.obj W Y)) ≫
        middle c Z X W Y := by
  unfold middle
  exact h.S X Y (G.obj Z W) ≪≫ rebracket (span (onL (G := G) X (h.R Y Z W))
    (eqToHom (G.assoc_obj X (G.obj Z W) Y).symm) (onR (G := G) (h.R X Z W) Y))

/-- The mixed comparison includes a Gray interchange between the
disjoint crossings of `X,Z` and `Y,W`. -/
def mixedExchange : c.atPair (G.obj X Y) (G.obj Z W) ≅
    middle c X Y Z W ≫
      (G.L (G.obj X Z) (c.atPair Y W) ≫ G.R (c.atPair X Z) (G.obj W Y)) ≫
        middle c Z X W Y :=
  h.mixedR X Y Z W ≪≫ whiskerLeftIso (middle c X Y Z W)
    (whiskerRightIso (G.interchanger (c.atPair X Z) (c.atPair Y W)) (middle c Z X W Y))

/-- The four higher braiding equations on the Gray monoid. -/
structure Coherent : Prop where
  /-- Two decompositions of `X|YZW`. -/
  right (a b d e : B) : h.splitLast a b d e = h.splitFirst a b d e
  /-- Two decompositions of `XYZ|W`. -/
  left (a b d e : B) : h.underLast a b d e = h.underFirst a b d e
  /-- Two decompositions of `XY|ZW`, with the disjoint crossings interchanged. -/
  mixed (a b d e : B) : h.mixedExchange a b d e = h.mixedS a b d e
  /-- The Breen equation comparing the Yang–Baxter pastings. -/
  breen (a b d : B) : h.yangBaxterR a b d = h.yangBaxterS a b d

end Crossing.Hexagons
end CatLib.TwoCategory.Gray
