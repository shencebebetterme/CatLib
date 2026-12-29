/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:40:03 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.IntegerChannels
public import CatLib.Models.RankFive.Verification
public import Mathlib.Basic.Complex.Basic

/-! # Channels and vacuum entries of the two order-four near-group rules -/

@[expose] public section
namespace CatLib.NearGroupFour
open FusionMultiplicity

def row : Shape → RankFive.Model
  | .klein => .nearGroupKlein
  | .cyclic => .nearGroupC4

variable (s : Shape)

theorem catalog : ∀ a b c, rule s a b c = RankFive.table (row s) a b c := by
  cases s <;> decide +kernel

def channels : VariableSlots Label 4 where
  unit := 0
  multiplicity := rule s
  bound := by cases s <;> decide +kernel
  left := by cases s <;> decide +kernel
  right := by cases s <;> decide +kernel

abbrev rules := (channels s).rules
def dual := RankFive.dual (row s)

theorem involutive : Function.Involutive (dual s) := by
  cases s <;> unfold Function.Involutive <;> decide +kernel

theorem vacuum_unique : ∀ a i, (rules s).allows (dual s a) a (rules s).unit i =
    decide (i = (rules s).unitSlot) := by
  cases s <;> decide +kernel

namespace Arithmetic
variable {R : Type} [Zero R] (A : Arithmetic R)

/-- The two diagonal vacuum coefficients are equal, and are either
one or the reciprocal dimension after division by the denominator. -/
abbrev Vacuum : Prop :=
  ∀ a : Label,
    (channels s).supported (A.symbols s).numerator a (dual s a) a a (0,0,0) (0,0,0) =
      (if a = 4 then A.invDim else A.scale) ∧
    (channels s).supported (A.symbols s).inverseNumerator
        (dual s a) a (dual s a) (dual s a) (0,0,0) (0,0,0) =
      (channels s).supported (A.symbols s).numerator a (dual s a) a a (0,0,0) (0,0,0)

end Arithmetic

/-- Integer equations and an exact evaluation in the complex numbers. -/
structure Certificate {R : Type} [Zero R] [Add R] (A : Arithmetic R)
    (value : R → ℂ) (den : ℂ) : Prop where
  evaluation : (A.symbols s).Evaluation value den
  rows : (A.symbols s).Rows
  columns : (A.symbols s).Columns
  pentagon : (A.symbols s).Pentagon
  triangle : (A.symbols s).Triangle (channels s)
  vacuum : A.Vacuum s
  invDim_ne : value A.invDim ≠ 0
  star_value : ∀ x, star (value x) = value (A.conj x)
  star_den : star den = den

end CatLib.NearGroupFour
