/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:49:45 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Transport

/-! # The two hexagon modifications

Following Schäppi, *The formal theory of Tannaka duality*, Definition
11.3.1 and Remark 11.3.2 (https://arxiv.org/abs/1112.5213), we spell
out modification naturality for arbitrary triples of 1-cells. Both
the tensor compositors and the pseudonaturality of the crossings occur
in the expanded route.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Crossing
variable (c : Crossing G) {X X' Y Y' Z Z' : B}

/-- Pass `X` across `Y` and then `Z`. -/
abbrev expandR (X Y Z : B) : G.obj X (G.obj Y Z) ⟶ G.obj (G.obj Y Z) X :=
  eqToHom (G.assoc_obj X Y Z).symm ≫ G.R (c.atPair X Y) Z ≫
    G.α Y X Z ≫ G.L Y (c.atPair X Z) ≫ eqToHom (G.assoc_obj Y Z X).symm

/-- Pass `Z` under `Y` and then `X`. -/
abbrev expandS (X Y Z : B) : G.obj (G.obj X Y) Z ⟶ G.obj Z (G.obj X Y) :=
  G.α X Y Z ≫ G.L X (c.atPair Y Z) ≫ eqToHom (G.assoc_obj X Z Y).symm ≫
    G.R (c.atPair X Z) Y ≫ G.α Z X Y

/-- Tensor a pseudonaturality square with the identity square on `h`. -/
def slideR (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    G.map (G.map f g) h ≫ G.R (c.atPair X' Y') Z' ≅
      G.R (c.atPair X Y) Z ≫ G.map (G.map g f) h :=
  (G.tensor.mapComp (a := (G.obj X Y,Z)) (b := (G.obj X' Y',Z')) (c := (G.obj Y' X',Z'))
    (G.map f g,h) (c.atPair X' Y',𝟙 Z')).symm ≪≫
    G.tensor.map₂Iso ((c.slide f g).prod ((ρ_ h) ≪≫ (λ_ h).symm)) ≪≫
    G.tensor.mapComp (a := (G.obj X Y,Z)) (b := (G.obj Y X,Z)) (c := (G.obj Y' X',Z'))
      (c.atPair X Y,𝟙 Z) (G.map g f,h)

/-- Tensor the identity square on `f` with a pseudonaturality square. -/
def slideL (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    G.map f (G.map g h) ≫ G.L X' (c.atPair Y' Z') ≅
      G.L X (c.atPair Y Z) ≫ G.map f (G.map h g) :=
  (G.tensor.mapComp (a := (X,G.obj Y Z)) (b := (X',G.obj Y' Z')) (c := (X',G.obj Z' Y'))
    (f,G.map g h) (𝟙 X',c.atPair Y' Z')).symm ≪≫
    G.tensor.map₂Iso (((ρ_ f) ≪≫ (λ_ f).symm).prod (c.slide g h)) ≪≫
    G.tensor.mapComp (a := (X,G.obj Y Z)) (b := (X,G.obj Z Y)) (c := (X',G.obj Z' Y'))
      (𝟙 X,c.atPair Y Z) (f,G.map h g)

set_option maxHeartbeats 800000 in
/-- Expanded route on all three inputs of the first hexagon. -/
def squareR (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    G.map f (G.map g h) ≫ c.expandR X' Y' Z' ≅
      c.expandR X Y Z ≫ G.map (G.map g h) f := by
  let q : G.map (G.map g f) h ≫ G.α Y' X' Z' ≫ G.L Y' (c.atPair X' Z') ≅
      (G.α Y X Z ≫ G.L Y (c.atPair X Z)) ≫ G.map g (G.map h f) :=
    rebase (c.slideL g f h) (G.assoc_obj Y X Z).symm rfl (by align_wires) (by align_wires)
  exact rebase (paste (c.slideR f g h) q) (G.assoc_obj X Y Z) (G.assoc_obj Y' Z' X').symm
    (by unfold expandR; align_wires) (by unfold expandR; align_wires)

set_option maxHeartbeats 800000 in
/-- Expanded route on all three inputs of the second hexagon. -/
def squareS (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    G.map (G.map f g) h ≫ c.expandS X' Y' Z' ≅
      c.expandS X Y Z ≫ G.map h (G.map f g) := by
  let q : G.map f (G.map h g) ≫ eqToHom (G.assoc_obj X' Z' Y').symm ≫ G.R (c.atPair X' Z') Y' ≅
      (eqToHom (G.assoc_obj X Z Y).symm ≫ G.R (c.atPair X Z) Y) ≫ G.map (G.map h f) g :=
    rebase (c.slideR f h g) (G.assoc_obj X Z Y) rfl (by align_wires) (by align_wires)
  exact rebase (paste (c.slideL f g h) q) (G.assoc_obj X Y Z).symm (G.assoc_obj Z' X' Y')
    (by unfold expandS; align_wires) (by unfold expandS; align_wires)

/-- Two invertible hexagon modifications with their naturality equations. -/
structure Hexagons where
  /-- Split the second input, `X|YZ`. -/
  R (X Y Z : B) : c.atPair X (G.obj Y Z) ≅ c.expandR X Y Z
  /-- Split the first input, `XY|Z`. -/
  S (X Y Z : B) : c.atPair (G.obj X Y) Z ≅ c.expandS X Y Z
  /-- The first modification square commutes. -/
  naturalR {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    whiskerLeftIso (G.map f (G.map g h)) (R X' Y' Z') ≪≫ c.squareR f g h =
      c.slide f (G.map g h) ≪≫ whiskerRightIso (R X Y Z) (G.map (G.map g h) f)
  /-- The second modification square commutes. -/
  naturalS {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    whiskerLeftIso (G.map (G.map f g) h) (S X' Y' Z') ≪≫ c.squareS f g h =
      c.slide (G.map f g) h ≪≫ whiskerRightIso (S X Y Z) (G.map h (G.map f g))

end Crossing
end CatLib.TwoCategory.Gray
