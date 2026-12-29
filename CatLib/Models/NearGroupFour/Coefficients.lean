/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:44 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.IntegerCoordinates
public import CatLib.Models.NearGroupFour.Symbols

/-! # Integral coordinates for the two near-group models of order four

Write ξ = exp(πi/4) and v = √(√2 − 1). We evaluate in three successive
quadratic extensions with i² = −1, ξ² = i and v² = (1 − i)ξ − 1.
The common denominator is 4. The noninvertible dimension is d = 2 + 2√2,
so 4/d = 2v² and 4/√d = 2√2 v. The two choices of b come from Izumi,
*A Cuntz algebra approach to the classification of near-group categories*,
arXiv:1512.04288, Examples 9.5 and 9.6.
-/

@[expose] public section
namespace CatLib.NearGroupFour.Coeff

export FusionMultiplicity.IntegerCoordinates (K L R withR withR_apply)

def gaussian (x y : K) : K := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

def quarter (x : K) : K := (-x.2,x.1)

def prod (x y : L) : L :=
  (gaussian x.1 y.1 + quarter (gaussian x.2 y.2),gaussian x.1 y.2 + gaussian x.2 y.1)

def square : L := ((-1,0),(1,-1))

def raw (x y : R) : R :=
  (prod x.1 y.1 + prod square (prod x.2 y.2),prod x.1 y.2 + prod x.2 y.1)

def times (x y : R) : R :=
  if x = 0 ∨ y = 0 then 0 else withR x fun a => withR y fun b => raw a b

def bar (x : L) : L := ((x.1.1,-x.1.2),(-x.2.2,-x.2.1))

def conj (x : R) : R := (bar x.1,bar x.2)

def eighth (x : L) : L := (quarter x.2,x.1)

def phase (x : R) : R := (eighth x.1,eighth x.2)

def rot (n : ℕ) (x : R) : R :=
  match n % 8 with
  | 0 => x
  | 1 => phase x
  | 2 => phase (phase x)
  | 3 => phase (phase (phase x))
  | 4 => -x
  | 5 => -phase x
  | 6 => -phase (phase x)
  | _ => -phase (phase (phase x))

def invDim : R := (((-2,0),(2,-2)),0)

/-- Four times the complex conjugate of b. For the cyclic group,
the odd entries are 1 − i(√2−1) ∓ v(1 + i(1+√2)). -/
def scalar : Shape → ℕ → R
  | _, 0 => -invDim
  | .klein, 1 => ((0,(-2,0)),0)
  | .klein, 2 => ((0,(0,2)),0)
  | .klein, _ => (((2,0),0),0)
  | .cyclic, 1 => (((1,1),(-1,-1)),((-1,-1),(-1,-1)))
  | .cyclic, 2 => (((0,2),0),0)
  | .cyclic, _ => (((1,1),(-1,-1)),((1,1),(1,1)))

def arithmetic (s : Shape) : Arithmetic R where
  scale := (((4,0),0),0)
  invDim := invDim
  half := (((2,0),0),0)
  u := (0,(0,(2,-2)))
  halfU := (0,(0,(1,-1)))
  scalar := scalar s
  rot := rot
  conj := conj
  times := times

end CatLib.NearGroupFour.Coeff
