/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:03:30 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Mates

/-! # Canonical candidates for the reversed hexagons

These components are characterized by preservation of the cancellation
modification. Their squares commute with the mates of the expanded
positive squares. Identifying those mates with pastings of the negative
crossings is a separate step.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Braiding
open Crossing
variable (b : Braiding G)

/-- The two expanded block crossings are adjoint equivalences. -/
def blockR (X Y Z : B) :
    Bicategory.Equivalence (G.obj X (G.obj Y Z)) (G.obj (G.obj Y Z) X) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (b.crossing.cancel.expandedR X Y Z).symm (b.crossing.cancelRev.expandedS Y Z X)

/-- The block equivalence for the second hexagon. -/
def blockS (X Y Z : B) :
    Bicategory.Equivalence (G.obj (G.obj X Y) Z) (G.obj Z (G.obj X Y)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (b.crossing.cancel.expandedS X Y Z).symm (b.crossing.cancelRev.expandedR Z X Y)

/-- Split the reversed crossing `X|YZ` by conjugating the positive hexagon `YZ|X`. -/
def mateR (X Y Z : B) :
    b.crossing.backward.atPair X (G.obj Y Z) ≅ b.crossing.backward.expandR X Y Z :=
  inverseCell (b.component (G.obj Y Z) X) (b.blockS Y Z X) (b.hex.S Y Z X)

/-- Split the reversed crossing `XY|Z` by conjugating the positive hexagon `Z|XY`. -/
def mateS (X Y Z : B) :
    b.crossing.backward.atPair (G.obj X Y) Z ≅ b.crossing.backward.expandS X Y Z :=
  inverseCell (b.component Z (G.obj X Y)) (b.blockR Z X Y) (b.hex.R Z X Y)

/-- A reversed hexagon is the mate precisely when expanding the crossings
and then contracting both pairs gives the specified block contraction. -/
theorem mateR_iff (X Y Z : B)
    (z : b.crossing.backward.atPair X (G.obj Y Z) ≅ b.crossing.backward.expandR X Y Z) :
    b.mateR X Y Z = z ↔
      b.crossing.cancel.cell (G.obj Y Z) X =
        whiskerRightIso (b.hex.S Y Z X) _ ≪≫ whiskerLeftIso _ z ≪≫
          b.crossing.cancel.expandedS Y Z X :=
  inverseCell_iff (b.component (G.obj Y Z) X) (b.blockS Y Z X) (b.hex.S Y Z X) z

/-- The analogous cancellation criterion for the reversed `XY|Z` hexagon. -/
theorem mateS_iff (X Y Z : B)
    (z : b.crossing.backward.atPair (G.obj X Y) Z ≅ b.crossing.backward.expandS X Y Z) :
    b.mateS X Y Z = z ↔
      b.crossing.cancel.cell Z (G.obj X Y) =
        whiskerRightIso (b.hex.R Z X Y) _ ≪≫ whiskerLeftIso _ z ≪≫
          b.crossing.cancel.expandedR Z X Y :=
  inverseCell_iff (b.component Z (G.obj X Y)) (b.blockR Z X Y) (b.hex.R Z X Y) z

variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

/-- Naturality of the reversed `X|YZ` components against the mate of
the expanded square for `YZ|X`. -/
theorem mateR_natural :
    (b.crossing.backward.slide f (G.map g h)).inv ≫ G.map f (G.map g h) ◁ (b.mateR X' Y' Z').hom =
      (b.mateR X Y Z).hom ▷ G.map (G.map g h) f ≫
        mateEquiv (b.blockS Y Z X).adj (b.blockS Y' Z' X').adj (b.braid.squareS g h f).hom := by
  have w := mate_naturality (b.component (G.obj Y Z) X) (b.component (G.obj Y' Z') X')
    (b.blockS Y Z X) (b.blockS Y' Z' X') (b.hex.S Y Z X) (b.hex.S Y' Z' X')
    (b.braid.slide (G.map g h) f) (b.braid.squareS g h f) (b.hex.naturalS g h f)
  rw [← mate_slide b.crossing (G.map g h) f]
  exact w

/-- Naturality of the reversed `XY|Z` components against the mate of
the expanded square for `Z|XY`. -/
theorem mateS_natural :
    (b.crossing.backward.slide (G.map f g) h).inv ≫ G.map (G.map f g) h ◁ (b.mateS X' Y' Z').hom =
      (b.mateS X Y Z).hom ▷ G.map h (G.map f g) ≫
        mateEquiv (b.blockR Z X Y).adj (b.blockR Z' X' Y').adj (b.braid.squareR h f g).hom := by
  have w := mate_naturality (b.component Z (G.obj X Y)) (b.component Z' (G.obj X' Y'))
    (b.blockR Z X Y) (b.blockR Z' X' Y') (b.hex.R Z X Y) (b.hex.R Z' X' Y')
    (b.braid.slide h (G.map f g)) (b.braid.squareR h f g) (b.hex.naturalR h f g)
  rw [← mate_slide b.crossing h (G.map f g)]
  exact w

end Braiding
end CatLib.TwoCategory.Gray
