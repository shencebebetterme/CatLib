/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:47:54 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Tensor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-! # Pseudonatural crossings and their reverses

A crossing consists of a strong transformation from tensor to transposed
tensor. A pseudonatural equivalence consists of two such crossings and
invertible modifications cancelling the composites in either order.
We give the second crossing in the transposed variables, so reversing
a crossing is involutive on all of its data.

See Gurski, *Loop spaces, and coherence for monoidal and braided monoidal
bicategories* (https://arxiv.org/abs/1102.0981), pp. 12–16. We use the
equivalence convention with two invertible modifications. At each pair
of objects we supply an adjoint equivalence by adjointification.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B]

/-- A pseudonatural family of crossings `XY ⟶ YX`. -/
abbrev Crossing (G : MonoidStructure B) :=
  Pseudofunctor.StrongTrans G.tensor ((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor)

variable {G : MonoidStructure B}
namespace Crossing

variable (c d : Crossing G) {X X' Y Y' : B}

/-- The component `c(X,Y) : XY ⟶ YX`. -/
abbrev atPair (X Y : B) : G.obj X Y ⟶ G.obj Y X := c.app (X,Y)

/-- The pseudonaturality square on arbitrary simultaneous inputs. -/
abbrev slide (f : X ⟶ X') (g : Y ⟶ Y') :
    G.map f g ≫ c.atPair X' Y' ≅ c.atPair X Y ≫ G.map g f :=
  c.naturality (a := (X,Y)) (b := (X',Y')) (f,g)

/-- Paste squares `f ≫ a' ≅ a ≫ g` and `g ≫ b' ≅ b ≫ h` horizontally. -/
def paste {A A' D D' E E' : B} {f : A ⟶ A'} {g : D ⟶ D'} {h : E ⟶ E'}
    {a : A ⟶ D} {a' : A' ⟶ D'} {b : D ⟶ E} {b' : D' ⟶ E'}
    (p : f ≫ a' ≅ a ≫ g) (q : g ≫ b' ≅ b ≫ h) :
    f ≫ a' ≫ b' ≅ (a ≫ b) ≫ h :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso p b' ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso a q ≪≫ (α_ _ _ _).symm

/-- The modification equation for cancelling two successive crossings.
The input square is the paste of their two pseudonaturality squares. -/
structure Cancellation where
  /-- The invertible component `c(X,Y) ≫ d(Y,X) ≅ 𝟙 (XY)`. -/
  cell (X Y : B) : c.atPair X Y ≫ d.atPair Y X ≅ 𝟙 (G.obj X Y)
  /-- Naturality for a pair of 1-cells. -/
  natural {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    whiskerLeftIso (G.map f g) (cell X' Y') ≪≫ ρ_ _ ≪≫ (λ_ _).symm =
      paste (c.slide f g) (d.slide g f) ≪≫ whiskerRightIso (cell X Y) (G.map f g)

end Crossing

/-- A pseudonatural equivalence `XY ≃ YX` with chosen inverse crossing. -/
structure CrossingEquivalence (G : MonoidStructure B) where
  /-- The positive crossing. -/
  forward : Crossing G
  /-- The inverse crossing with the arguments exchanged. -/
  backward : Crossing G
  /-- Cancellation starting with the positive crossing. -/
  cancel : forward.Cancellation backward
  /-- Cancellation starting with the negative crossing. -/
  cancelRev : backward.Cancellation forward

namespace CrossingEquivalence
variable (c : CrossingEquivalence G)

/-- Reverse the crossing. Its component on `X,Y` is the inverse on `Y,X`. -/
def reverse : CrossingEquivalence G :=
  ⟨c.backward,c.forward,c.cancelRev,c.cancel⟩

@[simp] theorem reverse_reverse : c.reverse.reverse = c := rfl

/-- The underlying adjoint equivalence at a pair of objects. -/
def component (X Y : B) : Bicategory.Equivalence (G.obj X Y) (G.obj Y X) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (c.cancel.cell X Y).symm (c.cancelRev.cell Y X)

@[simp] theorem reverse_component (X Y : B) :
    (c.reverse.component X Y).hom = (c.component Y X).inv := rfl

end CrossingEquivalence
end CatLib.TwoCategory.Gray
