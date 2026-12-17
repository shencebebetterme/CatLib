/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:57:43 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # The 2-condensation monad of a retract of the identity

A 2-condensation `c : Condensation X Y` gives a 2-condensation monad on `X` with
underlying endomorphism `c.f ≫ c.g`. Interchange of two middle cells proves
associativity and the two Frobenius relations. Only the special law needs
the retraction equation. The target of `c` splits this monad.

See Décoppet, *The Morita Theory of Fusion 2-Categories*,
§1.2.
-/

@[expose] public section
namespace CatLib.TwoCategory.Condensation
open CategoryTheory Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {X Y Z : B} (c : Condensation X Y)

/-- The multiplication in terms of explicit associators and unitors.
After rebracketing, it applies `c.retraction.r ▷ c.g` under `c.f`. -/
theorem mul_eq :
    c.mul = (α_ c.f c.g (c.f ≫ c.g)).hom ≫
      c.f ◁ ((α_ c.g c.f c.g).inv ≫ c.retraction.r ▷ c.g ≫ (λ_ c.g).hom) := by
  unfold mul
  bicategory

/-- The comultiplication applies `c.retraction.i ▷ c.g` under `c.f`,
then rebrackets to a product of two copies of `c.f ≫ c.g`. -/
theorem comul_eq :
    c.comul = c.f ◁ ((λ_ c.g).inv ≫ c.retraction.i ▷ c.g ≫
      (α_ c.g c.f c.g).hom) ≫ (α_ c.f c.g (c.f ≫ c.g)).inv := by
  unfold comul
  bicategory

/-- Contracting the two middle pairs of `(fg)(fg)(fg)` can be done in
either order by whisker exchange. -/
@[reassoc] theorem assoc :
    c.mul ▷ (c.f ≫ c.g) ≫ c.mul =
      (α_ _ _ _).hom ≫ (c.f ≫ c.g) ◁ c.mul ≫ c.mul := by
  unfold mul
  calc
    _ = 𝟙 _ ⊗≫ c.f ◁ (c.retraction.r ▷ (c.g ≫ c.f) ≫
          𝟙 Y ◁ c.retraction.r) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Inserting a pair on the right and then contracting on the left gives
the projector `mul ≫ comul`. -/
@[reassoc] theorem left_linear :
    c.mul ≫ c.comul = (c.f ≫ c.g) ◁ c.comul ≫ (α_ _ _ _).inv ≫ c.mul ▷ (c.f ≫ c.g) := by
  unfold mul comul
  calc
    _ = 𝟙 _ ⊗≫ c.f ◁ (c.retraction.r ▷ 𝟙 Y ≫
          𝟙 Y ◁ c.retraction.i) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Inserting a pair on the left and then contracting on the right gives
the same projector `mul ≫ comul`. -/
@[reassoc] theorem right_linear :
    c.mul ≫ c.comul = c.comul ▷ (c.f ≫ c.g) ≫ (α_ _ _ _).hom ≫ (c.f ≫ c.g) ◁ c.mul := by
  unfold mul comul
  calc
    _ = 𝟙 _ ⊗≫ c.f ◁ (𝟙 Y ◁ c.retraction.r ≫
          c.retraction.i ▷ 𝟙 Y) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Inserting and immediately contracting the middle pair acts by the identity. -/
@[reassoc (attr := simp)] theorem special : c.comul ≫ c.mul = 𝟙 (c.f ≫ c.g) := by
  unfold mul comul
  calc
    _ = 𝟙 _ ⊗≫ c.f ◁ (c.retraction.i ≫ c.retraction.r) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [c.retraction.retract]; bicategory

/-- The 2-condensation monad on `X` induced by the retract of `𝟙 Y` through
`X`. Its product and coproduct are the whiskered projection and inclusion. -/
def toCondensationMonad : CondensationMonad (c.f ≫ c.g) where
  mul := c.mul
  comul := c.comul
  assoc := c.assoc
  left_linear := c.left_linear
  right_linear := c.right_linear
  special := c.special

/-- The target `Y` splits the induced 2-condensation monad via the identity
comparison on `c.f ≫ c.g`. -/
def splitting : c.toCondensationMonad.Splitting where
  target := Y
  condensation := c
  iso := Iso.refl _
  mul := by simp [toCondensationMonad]
  comul := by simp [toCondensationMonad]

/-- An equivalence gives a 2-condensation via the inverse counit
`𝟙 Y ≅ e.inv ≫ e.hom`. -/
def ofEquivalence (e : Bicategory.Equivalence X Y) : Condensation X Y where
  f := e.hom
  g := e.inv
  retraction := Retract.ofIso e.counit.symm

/-- Condensations compose. Insert the first retraction into the middle of
the second to obtain `Retract (𝟙 Z) ((d.g ≫ c.g) ≫ (c.f ≫ d.f))`. -/
def comp (d : Condensation Y Z) : Condensation X Z where
  f := c.f ≫ d.f
  g := d.g ≫ c.g
  retraction := d.retraction.trans {
    i := 𝟙 _ ⊗≫ d.g ◁ c.retraction.i ▷ d.f ⊗≫ 𝟙 _
    r := 𝟙 _ ⊗≫ d.g ◁ c.retraction.r ▷ d.f ⊗≫ 𝟙 _
    retract := by
      calc
        _ = 𝟙 _ ⊗≫ d.g ◁ (c.retraction.i ≫ c.retraction.r) ▷ d.f ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [c.retraction.retract]; bicategory }

end CatLib.TwoCategory.Condensation
