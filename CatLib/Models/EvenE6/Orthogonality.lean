/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenE6.Inverses

/-! # Positive inner products on the even E₆ multiplicity spaces

In the Appendix A gauge, the two invertible summands in the square of
the noninvertible simple have squared norm 2 + 2√3. All other vertex
basis vectors have squared norm one. Multiplying the two vertex weights
on each path gives the diagonal Gram matrix of each bracketing.
-/

@[expose] public section
namespace CatLib.EvenE6
open Coeff

def vertexGram (a b c : Label) : Coeff :=
  if a = 2 ∧ b = 2 ∧ c ≠ 2 then (2,2,0,0) else (1,0,0,0)

noncomputable def vertexWeight (a b c : Label) : ℝ :=
  if a = 2 ∧ b = 2 ∧ c ≠ 2 then 2 + 2 * Real.sqrt 3 else 1

theorem vertexWeight_pos (a b c : Label) : 0 < vertexWeight a b c := by
  unfold vertexWeight
  split <;> positivity

private theorem value_vertexGram (a b c : Label) :
    value (vertexGram a b c) = (vertexWeight a b c : ℂ) := by
  unfold vertexGram vertexWeight
  split <;> simp [value]

private theorem value_conjugate (u : Coeff) : value (conjugate u) = star (value u) := by
  rcases u with ⟨a,b,c,d⟩
  simp [value, conjugate]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem weighted_inverse : ∀ (a b c t x : Label) (i : Fin (multiplicity a b x))
    (j : Fin (multiplicity x c t)) (y : Label) (k : Fin (multiplicity b c y))
    (l : Fin (multiplicity a y t)),
    times (inverseNumerator a b c t x i j y k l) (times (vertexGram a b x) (vertexGram x c t)) =
    times (conjugate (numerator a b c t x i j y k l)) (times (vertexGram b c y) (vertexGram a y t)) := by
  decide +kernel

/-- The reverse change of basis is the Hilbert adjoint for the two path metrics. -/
theorem recoupling_weighted_adjoint (a b c t x : Label) (i : Fin (multiplicity a b x))
    (j : Fin (multiplicity x c t)) (y : Label) (k : Fin (multiplicity b c y))
    (l : Fin (multiplicity a y t)) :
    G a b c t x i j y k l * ((vertexWeight a b x : ℂ) * vertexWeight x c t) =
      star (F a b c t x i j y k l) * ((vertexWeight b c y : ℂ) * vertexWeight a y t) := by
  have h := congrArg value (weighted_inverse a b c t x i j y k l)
  simp only [value_times, value_vertexGram, value_conjugate] at h
  unfold F G
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using congrArg (fun z : ℂ => z / 8) h

end CatLib.EvenE6
