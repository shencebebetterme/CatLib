/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:53 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Basic

/-! # Syllepsis, symmetry and cancellation of expanded crossings

We use the inverse orientation to Schäppi, *The formal theory of Tannaka
duality*, Definition 11.4.1 (https://arxiv.org/abs/1112.5213). The two
syllepsis equations expand each crossing of the double braiding by a
hexagon and cancel the two inner and then the two outer crossings.
Symmetry asks that either adjacent pair in a triple crossing cancel
with the same result.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Crossing.Cancellation
variable {c d : Crossing G}

/-- Cancel `f u v g` using `u v ≅ 𝟙` then `f g ≅ 𝟙`, allowing a strict
reassociation between the two pairs. -/
def nested {A C D E : B} {f : A ⟶ C} {g : C ⟶ A} {u : D ⟶ E} {v : E ⟶ D}
    (e : C = D) (p : f ≫ g ≅ 𝟙 A) (q : u ≫ v ≅ 𝟙 D) :
    f ≫ eqToHom e ≫ u ≫ v ≫ eqToHom e.symm ≫ g ≅ 𝟙 A := by
  subst D
  exact pre f (whiskerRightIso q g) (by simp) (by simp) ≪≫ p

variable (k : c.Cancellation d)

/-- Cancellation tensoring on the left. -/
def left (X Y Z : B) :
    G.L X (c.atPair Y Z) ≫ G.L X (d.atPair Z Y) ≅ 𝟙 (G.obj X (G.obj Y Z)) :=
  eqToIso (G.L_comp X _ _).symm ≪≫ (G.tensoringLeft X).map₂Iso (k.cell Y Z) ≪≫
    (G.tensoringLeft X).mapId _

/-- Cancellation tensoring on the right. -/
def right (X Y Z : B) :
    G.R (c.atPair X Y) Z ≫ G.R (d.atPair Y X) Z ≅ 𝟙 (G.obj (G.obj X Y) Z) :=
  eqToIso (G.R_comp _ _ Z).symm ≪≫ (G.tensoringRight Z).map₂Iso (k.cell X Y) ≪≫
    (G.tensoringRight Z).mapId _

omit [Strict B] in
theorem wire_id {X Y : B} (p : X = Y) : HEq (𝟙 X) (𝟙 Y) := by subst Y; rfl

/-- In `X|YZ` cancel the pair involving `Z` first. -/
def expandedR (X Y Z : B) :
    c.expandR X Y Z ≫ d.expandS Y Z X ≅ 𝟙 (G.obj X (G.obj Y Z)) :=
  rebase (nested (G.assoc_obj Y X Z) (k.right X Y Z) (k.left Y X Z))
    (G.assoc_obj X Y Z) (G.assoc_obj X Y Z) (by unfold expandR expandS; align_wires)
    (wire_id (G.assoc_obj X Y Z))

/-- In `XY|Z` cancel the pair involving `X` first. -/
def expandedS (X Y Z : B) :
    c.expandS X Y Z ≫ d.expandR Z X Y ≅ 𝟙 (G.obj (G.obj X Y) Z) :=
  rebase (nested (G.assoc_obj X Z Y).symm (k.left X Y Z) (k.right X Z Y))
    (G.assoc_obj X Y Z).symm (G.assoc_obj X Y Z).symm (by unfold expandS expandR; align_wires)
    (wire_id (G.assoc_obj X Y Z).symm)

/-- Expand both crossings of `X|YZ` and cancel the two nested pairs. -/
def cancelR (h : c.Hexagons) (j : d.Hexagons) (X Y Z : B) :
    c.atPair X (G.obj Y Z) ≫ d.atPair (G.obj Y Z) X ≅ 𝟙 (G.obj X (G.obj Y Z)) :=
  whiskerRightIso (h.R X Y Z) _ ≪≫ whiskerLeftIso _ (j.S Y Z X) ≪≫ k.expandedR X Y Z

/-- Expand both crossings of `XY|Z` and cancel the two nested pairs. -/
def cancelS (h : c.Hexagons) (j : d.Hexagons) (X Y Z : B) :
    c.atPair (G.obj X Y) Z ≫ d.atPair Z (G.obj X Y) ≅ 𝟙 (G.obj (G.obj X Y) Z) :=
  whiskerRightIso (h.S X Y Z) _ ≪≫ whiskerLeftIso _ (j.R Z X Y) ≪≫ k.expandedS X Y Z

end Crossing.Cancellation

/-- A syllepsis contracts the double braiding, compatibly with the two
hexagons in the two possible block sizes. -/
structure Syllepsis (b : Braiding G) where
  /-- An invertible modification `β(X,Y) β(Y,X) ≅ 𝟙`. -/
  contraction : b.braid.Cancellation b.braid
  /-- Contracting `X|YZ` agrees with successive contractions. -/
  right (X Y Z : B) :
    contraction.cell X (G.obj Y Z) = contraction.cancelR b.hex b.hex X Y Z
  /-- Contracting `XY|Z` agrees with successive contractions. -/
  left (X Y Z : B) :
    contraction.cell (G.obj X Y) Z = contraction.cancelS b.hex b.hex X Y Z

/-- A symmetry equates the two contractions of the triple crossing. -/
structure Symmetry (b : Braiding G) extends Syllepsis b where
  /-- The two cancellation paths `β(X,Y) β(Y,X) β(X,Y) ≅ β(X,Y)` agree. -/
  triple (X Y : B) :
    whiskerRightIso (contraction.cell X Y) (b.braid.atPair X Y) ≪≫ λ_ _ =
      α_ _ _ _ ≪≫ whiskerLeftIso (b.braid.atPair X Y) (contraction.cell Y X) ≪≫ ρ_ _

namespace Syllepsis
variable {b : Braiding G} (s : Syllepsis b)

/-- The transposed crossing itself can serve as the inverse. -/
def involutive : CrossingEquivalence G :=
  ⟨b.braid, b.braid, s.contraction, s.contraction⟩

/-- With this choice the reversed braiding has unchanged forward hexagons. -/
def reverse : Braiding G := ⟨s.involutive.reverse, b.hex, b.coherent⟩

@[simp] theorem reverse_braid : s.reverse.braid = b.braid := rfl

end Syllepsis
end CatLib.TwoCategory.Gray
