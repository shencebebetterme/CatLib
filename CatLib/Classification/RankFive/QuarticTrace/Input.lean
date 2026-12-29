/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:09 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Even

/-!
# Trace data for quartic descent

The ordinary and signed rational codegrees are `f` and `g`, with
integral ratio `r`. The four places need not be in any chosen group
order here. See S. Palcoux, *Grothendieck rings of complex fusion
categories: rank 5*, hexagon:2611.00986v3, §6.3, pp. 11–13.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.QuarticTrace

/-- The sum on the pair `{0,i}` minus the sum on its complement.
This is the Fourier coefficient when the pair is a subgroup of order two. -/
def coeff (x : Fin 4 → ℝ) (i : Fin 4) : ℝ := 2*(x 0 + x i) - ∑ j, x j

/-- Common inputs to cyclic and biquadratic descent. -/
structure TraceData (f g r A : ℕ) (q α : Fin 4 → ℝ) : Prop where
  low : 4 ≤ f
  prod : g = f*r
  pos : 0 < r
  large : 4 < A
  trace : ∑ i, α i = (A : ℝ)
  cong : A ≡ 4*r [MOD g]
  mass : ∑ i, q i = 1 - 1/(g : ℝ)
  pair : ∑ i, q i * α i = 1 - 1/(f : ℝ)
  minimum : 0 < α 0
  least : ∀ i, α 0 ≤ α i
  distinct : Function.Injective α

end CatLib.RankFive.QuarticTrace
