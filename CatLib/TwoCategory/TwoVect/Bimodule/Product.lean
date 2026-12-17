/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:16:03 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Bimodule.Regular
public import CatLib.TwoCategory.TwoVect.Bimodule.Unit

/-! # Relative product with the internal regular bimodule

For an algebra `R` and an internal bimodule `P`, the product with
`R.regularBimodule` is represented by `P` with both its outer actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.InternalBimodule
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {A B : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier]

/-- Bimodule pairings with any presentation of the regular actions. -/
abbrev RegularPairing [MonoidalCategory B.carrier] (P : InternalBimodule A B)
    {L : MonoidalLeftAction B.carrier B.carrier}
    {S : MonoidalRightAction B.carrier B.carrier}
    (hL : L = selfLeftAction B.carrier)
    (hS : S = selfRightAction B.carrier) :=
    letI := L
    letI := S
    letI := Algebra.regularInterchange hL hS
    BimoduleTensorProduct.{u,u+1} k A.carrier B.carrier B.carrier
      P.space.carrier B.carrier P.space.carrier

/-- The unit pairing transported to a presentation of the regular actions. -/
def rightUnitOfEq [MonoidalCategory B.carrier] (P : InternalBimodule A B)
    {L : MonoidalLeftAction B.carrier B.carrier}
    {S : MonoidalRightAction B.carrier B.carrier}
    (hL : L = selfLeftAction B.carrier)
    (hS : S = selfRightAction B.carrier) : RegularPairing P hL hS := by
  subst L S
  exact P.rightUnit

/-- The internal right unit law, with the given multiplication 1-cell of
`R` on both sides of the regular factor. The representing bimodule is `P`. -/
def productRegular (R : Algebra B) :
    letI := R.monoidal
    ∀ P : InternalBimodule A B,
      RegularPairing P (L := R.regularLeft.action) (S := R.regularRight.action)
        R.regularLeft_action R.regularRight_action := by
  letI := R.monoidal
  intro P
  exact rightUnitOfEq (A := A) (B := B) P (L := R.regularLeft.action)
    (S := R.regularRight.action) R.regularLeft_action R.regularRight_action

end CatLib.TwoCategory.TwoVect.InternalBimodule
