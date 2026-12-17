/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:56:56 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.MateHexagon

/-! # Reversing the crossing

The two inverse hexagon components exist in any braided Gray monoid.
Their construction identifies two inverses of the same block crossing.
Here we prove the naturality and higher equations for the reversed
hexagons when parallel invertible 2-cells are unique, including all
locally discrete 2-categories. This restriction is only on 2-cells,
so distinct parallel 1-cells and non-symmetric braidings are allowed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Braiding
variable (b : Braiding G)

/-- The inverse of `YZ|X` splits at `Y,Z` using the other hexagon. -/
def reverseR (X Y Z : B) :
    b.crossing.backward.atPair X (G.obj Y Z) ≅ b.crossing.backward.expandR X Y Z :=
  b.mateR X Y Z

/-- The inverse of `Z|XY` splits at `X,Y` using the other hexagon. -/
def reverseS (X Y Z : B) :
    b.crossing.backward.atPair (G.obj X Y) Z ≅ b.crossing.backward.expandS X Y Z :=
  b.mateS X Y Z

variable [∀ (X Y : B) (f g : X ⟶ Y), Subsingleton (f ≅ g)]

/-- The inverse hexagons satisfy both
modification equations by uniqueness of parallel isomorphisms. -/
def reverseHexagons : b.crossing.backward.Hexagons where
  R := b.reverseR
  S := b.reverseS
  naturalR _ _ _ := Subsingleton.elim _ _
  naturalS _ _ _ := Subsingleton.elim _ _

/-- Reverse braiding `β'(X,Y) = β(Y,X)⁻¹` when there is at most one
invertible 2-cell between any two parallel 1-cells. -/
def reverse : Braiding G where
  crossing := b.crossing.reverse
  hex := b.reverseHexagons
  coherent := {
    right := fun _ _ _ _ => Subsingleton.elim _ _
    left := fun _ _ _ _ => Subsingleton.elim _ _
    mixed := fun _ _ _ _ => Subsingleton.elim _ _
    breen := fun _ _ _ => Subsingleton.elim _ _ }

@[simp] theorem reverse_component (X Y : B) :
    (b.reverse.component X Y).hom = (b.component Y X).inv := rfl

/-- Reversing twice preserves all crossing, hexagon and coherence data. -/
@[simp] theorem reverse_reverse : b.reverse.reverse = b := by
  let _ : Subsingleton b.crossing.forward.Hexagons := by
    constructor
    rintro ⟨p,q,_,_⟩ ⟨r,s,_,_⟩
    obtain rfl : p = r := by funext; exact Subsingleton.elim _ _
    obtain rfl : q = s := by funext; exact Subsingleton.elim _ _
    rfl
  have p : b.reverse.reverse.hex = b.hex :=
    Subsingleton.elim (α := b.crossing.forward.Hexagons) _ _
  change Braiding.mk b.crossing b.reverse.reverse.hex _ = _
  congr

end Braiding

namespace Syllepsis
variable {b : Braiding G} (s : Syllepsis b)

/-- If the original crossing is chosen as its transposed inverse, the
reversed hexagon computed by mates is precisely the original one. -/
theorem mateR_eq (X Y Z : B) : s.reverse.mateR X Y Z = b.hex.R X Y Z :=
  (s.reverse.mateR_iff X Y Z (b.hex.R X Y Z)).mpr (s.left Y Z X)

/-- The second reversed hexagon is recovered by the other syllepsis equation. -/
theorem mateS_eq (X Y Z : B) : s.reverse.mateS X Y Z = b.hex.S X Y Z :=
  (s.reverse.mateS_iff X Y Z (b.hex.S X Y Z)).mpr (s.right Z X Y)

end Syllepsis
end CatLib.TwoCategory.Gray
