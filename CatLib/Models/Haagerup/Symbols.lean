/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:18:18 +08:00
-/
module

public import CatLib.Models.Haagerup.Coefficients
public import CatLib.FusionCategory.FusionMultiplicity.LineDuality

/-! # The transparent complex Haagerup table

See Huang and Lin, *The F-Symbols for Transparent Haagerup-Izumi Fusion
Categories with G = ℤ₂ₙ₊₁*, arXiv:2007.00670, §§4–5. We check the solution
directly. Labels 0,1,2 stand for powers of g and 3,4,5 for gⁱρ.
-/

@[expose] public section
namespace CatLib.Haagerup
open Coeff FusionMultiplicity

abbrev Label := Fin 6

def allows (a b c : Label) : Bool :=
  if a.val < 3 then decide (c.val = (a.val+b.val)%3 + (if b.val < 3 then 0 else 3))
  else if b.val < 3 then decide (c.val = (a.val+3-b.val)%3 + 3)
  else decide (c.val ≥ 3 ∨ c.val = (a.val+6-b.val)%3)

def rules : Rules Label Unit where
  unit := 0
  unitSlot := ()
  allows a b c _ := allows a b c
  unit_left := by decide +kernel
  unit_right := by decide +kernel

inductive Entry where
  | zero | one | vacuum | mixed | diag | off | plus | minus
  deriving DecidableEq

def Entry.num (inv : Bool) : Entry → R
  | .zero => 0
  | .one => six
  | .vacuum => (((0,6),0),0)
  | .mixed => ((0,(6,0)),0)
  | .diag => (((4,-2),0),0)
  | .off => (((-2,-2),0),0)
  | .plus => (((1,1),0),((if inv then -3 else 3,0),0))
  | .minus => (((1,1),0),((if inv then 3 else -3,0),0))

def admissible (a b c d x y : Label) : Bool :=
  allows a b x && allows x c d && allows b c y && allows a y d

def entry (a b c d x y : Label) : Entry :=
  if !admissible a b c d x y then .zero
  else if a.val < 3 ∨ b.val < 3 ∨ c.val < 3 ∨ d.val < 3 then .one
  else if x.val < 3 then if y.val < 3 then .vacuum else .mixed
  else if y.val < 3 then .mixed
  else
    let i := (d.val+b.val+12-a.val-c.val)%3
    let j := (x.val+y.val+12-a.val-c.val)%3
    if i+j = 0 then .diag
    else if i+j = 3 then (if i = 1 then .plus else .minus)
    else .off

def num (inv : Bool) (a b c d x y : Label) : R := (entry a b c d x y).num inv

noncomputable def symbol (inv : Bool) (a b c d x y : Label) : ℂ :=
  value (num inv a b c d x y) / 6

theorem support {inv : Bool} {a b c d x y : Label} (h : symbol inv a b c d x y ≠ 0) :
    allows a b x ∧ allows x c d ∧ allows b c y ∧ allows a y d := by
  by_contra hn
  have hz : admissible a b c d x y = false := by
    simpa [admissible,and_assoc] using hn
  simp [symbol,num,entry,hz,Entry.num] at h

theorem triangle : ∀ a b d : Label, allows a b d → ∀ q : Label,
    entry a 0 b d a q = if q = b then .one else .zero := by decide +kernel

end CatLib.Haagerup
