/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 09:21:24 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-! # Pseudofunctors preserve 2-condensations -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
variable {B D : Type*} [Bicategory B] [Bicategory D]

/-- Send the retract of `𝟙 Y` through `c.g ≫ c.f` to the retract of
`𝟙 (F.obj Y)` through `F.map c.g ≫ F.map c.f`. -/
def Condensation.map {X Y : B} (c : Condensation X Y) (F : Pseudofunctor B D) :
    Condensation (F.obj X) (F.obj Y) where
  f := F.map c.f
  g := F.map c.g
  retraction :=
    ((Retract.ofIso (F.mapId Y).symm).trans (c.retraction.map (F.mapFunctor Y Y))).trans
      (Retract.ofIso (F.mapComp c.g c.f))

end CatLib.TwoCategory
