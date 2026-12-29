/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:20 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Input

/-!
# Cyclic input for quartic descent

Order the four places cyclically with the minimum at zero and choose
the orientation in which `α 3 < α 1`. Only the first and second
translate multiplicities are needed. See S. Palcoux, *Grothendieck rings
of complex fusion categories: rank 5*, hexagon:2611.00986v3, §6.3,
pp. 11–13.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.CyclicQuartic
open QuarticTrace

/-- Rational bounds for the deviations of all pairs. -/
def cutoff (g : ℕ) : ℝ := if g = 4 then 654/1000 else 708/1000

/-- Cyclic Fourier bounds and the two integral alternating products. -/
structure Data (f g r A : ℕ) (q α : Fin 4 → ℝ) : Prop extends TraceData f g r A q α where
  least_q : ∀ i, q 0 ≤ q i
  orient : α 3 < α 1
  n1 : ∃ n : ℕ, (q 1-q 0)*(α 2-α 1) + (q 2-q 0)*(α 3-α 2) - (q 3-q 0)*(α 3-α 0) = n
  n2 : ∃ n : ℕ, (α 1-α 3)*(q 3-q 1) - (α 2-α 0)*(q 2-q 0) = n
  bound : |coeff q 2| ≤ cutoff g
  adjacent : |q 2 - q 0 + (q 3 - q 1)| ≤ cutoff g
  faithful : (q 2 - q 0)^2 + (q 3 - q 1)^2 ≤ 1/4
  square : coeff α 2 ≠ 0 →
    ∃ u : ℕ, (coeff α 2)^2 = u ∧ ¬ IsSquare u ∧ u + 16*r^2 ≡ A^2 [MOD 4*g] ∧
      ((coeff q 2)^2 ≤ 1/3 ∨ IsSquare (2*u))
  products : ∃ C : ℕ, α 0*α 2 + α 1*α 3 = C ∧ C ≡ 2*r^2 [MOD g]
  norm : ∃ H : ℕ, α 0*α 2*(α 1*α 3) = H ∧ H ≡ r^4 [MOD g]
  diff : ∃ z : ℤ, coeff α 2 * (α 0*α 2 - α 1*α 3) = z
  alt : ∃ z : ℤ, coeff α 2 * (α 0 - α 2)*(α 1 - α 3) = z

end CatLib.RankFive.CyclicQuartic
