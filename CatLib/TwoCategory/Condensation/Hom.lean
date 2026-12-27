/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 09:32:33 +08:00
-/
module
public import CatLib.TwoCategory.Condensation.Basic
public import Mathlib.CategoryTheory.Whiskering

/-! # Retractions on hom categories induced by condensations

Condensing either endpoint splits the identity functor on the smaller
hom category through the larger one. The two retractions can be nested,
so the construction is natural in the 1-morphism without any linearity
or finiteness assumption.
-/

@[expose] public section
namespace CatLib.TwoCategory.Condensation
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {A A' X Y : B} (c : Condensation A X)

/-- Extension from a condensed source and restriction back. -/
def precompRetract (Y : B) :
    Retract (𝟭 (X ⟶ Y)) (precomp Y c.f ⋙ precomp Y c.g) :=
  (Retract.ofIso (leftUnitorNatIso X Y).symm).trans
    ((c.retraction.map (precomposing X X Y)).trans
      (Retract.ofIso (associatorNatIsoRight c.g c.f Y)))

/-- Extension to an ambient target and projection back. -/
def postcompRetract (Z : B) :
    Retract (𝟭 (Z ⟶ X)) (postcomp Z c.g ⋙ postcomp Z c.f) :=
  (Retract.ofIso (rightUnitorNatIso Z X).symm).trans
    ((c.retraction.map (postcomposing Z X X)).trans
      (Retract.ofIso (associatorNatIsoLeft Z c.g c.f).symm))

/-- Simultaneous extension and restriction at both endpoints. -/
def homRetract (d : Condensation A' Y) :
    Retract (𝟭 (X ⟶ Y))
      ((precomp Y c.f ⋙ postcomp A d.g) ⋙ (postcomp A d.f ⋙ precomp Y c.g)) :=
  (c.precompRetract Y).trans
    (((d.postcompRetract A).map ((Functor.whiskeringLeft _ _ _).obj (precomp Y c.f))).map
      ((Functor.whiskeringRight _ _ _).obj (precomp Y c.g)))

end CatLib.TwoCategory.Condensation
