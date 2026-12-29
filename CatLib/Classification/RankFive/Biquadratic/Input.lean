/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:11:57 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Input

/-!
# Biquadratic input for the descent argument

The four embeddings are indexed so that the reciprocal dimensions
`q i` are increasing. In case the largest two are equal, use the order
in which the corresponding values `α i` are decreasing. Only two of the
three nonidentity translates in equation (6.2) are used.

See S. Palcoux, *Grothendieck rings of complex fusion categories:
rank 5*, hexagon:2611.00986v3, §6.3, pp. 11–12.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Biquadratic

open QuarticTrace
export QuarticTrace (coeff)

/-- Trace, integrality, and conductor bounds in the biquadratic field. -/
structure Data (f g r A : ℕ) (q α : Fin 4 → ℝ) : Prop extends TraceData f g r A q α where
  order : q 0 ≤ q 1 ∧ q 1 ≤ q 2 ∧ q 2 ≤ q 3
  tie : q 2 = q 3 → α 3 < α 2
  n1 : ∃ n : ℕ, -(q 1-q 0)*(α 1-α 0) - (q 2-q 3)*(α 2-α 3) = n
  n3 : ∃ n : ℕ, -(q 3-q 0)*(α 3-α 0) - (q 1-q 2)*(α 1-α 2) = n
  bound : |coeff q 1| ≤ 708/1000
  second : |coeff q 2| ≤ 578/1000 ∨ |coeff q 3| ≤ 578/1000
  square : ∀ i, i ≠ 0 → coeff α i ≠ 0 →
    ∃ x : ℕ, (coeff α i)^2 = x ∧ ¬ IsSquare x ∧ x + 16*r^2 ≡ A^2 [MOD 4*g]
  triple : ∃ z : ℤ, coeff α 1 * coeff α 2 * coeff α 3 = z

end CatLib.RankFive.Biquadratic
