/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:14:56 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.CubicPhase

/-! # Residual equations in the basic position -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The residual quadrics in the eight free coordinates. Here `t` is
the inverse vacuum, `z` the bicharacter on a pair of generators, and
`a,b,c,d,e,f,g,h` are indexed by 2,5,14,18,19,21,22,30 respectively. -/
structure Balance (t z a b c d e f g h : ℂ) : Prop where
  square : 2*a^2 + 2*a + 1 + t = 0
  left : (3*a+1-z)*b = 0
  right : (3*a+1-z)*c = 0
  trace : 2*b*c + (1+2*z)*(1+2*a) - t = 0
  upper : ((3+6*z)*a+2+3*z)*e + b*g = 0
  lower : ((3+6*z)*a+2+3*z)*g + c*e = 0
  middle : 2*d^2 + 2*((1+3*z)*a+1+2*z)*d + (1+z)+(2+z)*t + z*a + 2*e*g = 0
  outer : f*h - d^2 - ((1+3*z)*a+1+2*z)*d - (1+z)*(a+b*h) + (z-1)*t - 1 = 0

/-- Six fixed coordinates, a fixed nonzero product and a single
remaining diagonal change of basis. -/
structure Balanced (t z a b c d e f g h : ℂ) : Prop where
  trace : (1+2*z)*(1+2*a) = t
  left : b = 0
  right : c = 0
  middle : 2*d + (1+3*z)*a + 1+2*z = 0
  upper : e = 0
  lower : g = 0
  product : 4*f*h + z*(7*t+3) = 0
  nonzero : f ≠ 0

end CatLib.IzumiXu.Classification.Double
