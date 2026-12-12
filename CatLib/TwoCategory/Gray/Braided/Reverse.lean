module

public import CatLib.TwoCategory.Gray.Braided.Symmetry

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

/-- Two inverses of a 1-cell are isomorphic via insertion and cancellation. -/
def compareInverse {X Y : B} {f : X ⟶ Y} {x y : Y ⟶ X}
    (p : x ≫ f ≅ 𝟙 Y) (q : f ≫ y ≅ 𝟙 X) : x ≅ y :=
  (ρ_ x).symm ≪≫ whiskerLeftIso x q.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso p y ≪≫ λ_ y

/-- The inverse of `YZ|X` splits at `Y,Z` using the other hexagon. -/
def reverseR (X Y Z : B) :
    b.crossing.backward.atPair X (G.obj Y Z) ≅ b.crossing.backward.expandR X Y Z :=
  compareInverse (b.crossing.cancelRev.cell X (G.obj Y Z))
    (whiskerRightIso (b.hex.S Y Z X) _ ≪≫ b.crossing.cancel.expandedS Y Z X)

/-- The inverse of `Z|XY` splits at `X,Y` using the other hexagon. -/
def reverseS (X Y Z : B) :
    b.crossing.backward.atPair (G.obj X Y) Z ≅ b.crossing.backward.expandS X Y Z :=
  compareInverse (b.crossing.cancelRev.cell (G.obj X Y) Z)
    (whiskerRightIso (b.hex.R Z X Y) _ ≪≫ b.crossing.cancel.expandedR Z X Y)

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
end CatLib.TwoCategory.Gray
