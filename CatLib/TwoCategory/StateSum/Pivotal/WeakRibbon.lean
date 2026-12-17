/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:18:37 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WeakMate

/-! # Open pivotal laws on loops for a weak monoidal tensor

Only loops, a single bent triangle and the ribbon condition on open
strands enter the spherical restriction argument. The cap equivalences
determine the mate, its comparison for products and the slide. The
construction does not require strict associativity of the tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {T : B × B ⥤ᵖ B} {I X : B}

namespace LoopDual
variable (d : LoopDual T I X) {f : X ⟶ X}

/-- The unit of a planar adjunction, transported across the evaluation. -/
abbrev cup (a : Ambi f) := a.turnCup d.mate d.unit (d.pair f a.star)

/-- The counit of the opposite planar adjunction transported the same way. -/
abbrev cap (a : Ambi f) := a.turnCap d.mate d.unit (d.pair f a.star)

/-- The bent triangle at the mate and the open ribbon equation in
adjoint coordinates, restricted to loops at one object. -/
structure OpenRibbon (P : Planar B) : Prop where
  triangle (f : X ⟶ X) :
    leftZigzag (d.cup (P.dual f).flip) (d.cap (P.dual f)) =
      (λ_ (d.mate.obj f)).hom ≫ (ρ_ _).inv
  ribbon (f : X ⟶ X) :
    (P.dual (d.mate.obj f)).Ribbon (d.cup (P.dual f))
      (P.dual (d.mate.obj (P.dual f).star)) (d.cup (P.dual f).flip)

/-- Construct the turn of loops from the open diagrams. In particular
twist cancellation and the slide of a coupon are consequences. -/
def loopTurn {P : Planar B} (h : d.OpenRibbon P) :
    LoopTurn P d.R d.L X d.dual rfl d.ev where
  mate := d.mate
  unit := d.unit
  pair f := d.pair f (P.dual f).star
  natural u := d.natural u _
  slide := d.slide
  cancel f := (h.ribbon f).cancel (h.triangle f)

end LoopDual

/-- The part of a pivotal structure seen by loops. Tensoring on
either side preserves the planar adjunctions. Object duality is given
on loops by the two cap equivalences, with the open pivotal laws above.
There are no conditions on closed diagrams. -/
structure LoopPivotal (T : B × B ⥤ᵖ B) (I : B) where
  planar : Planar B
  compatible : Compatible planar
  right (D : B) : Preserves planar ((sectL B D).toPseudofunctor.comp T)
  left (X : B) : Preserves planar ((sectR X B).toPseudofunctor.comp T)
  fold (X : B) : LoopDual T I X
  ribbon (X : B) : (fold X).OpenRibbon planar

end CatLib.TwoCategory.StateSum
