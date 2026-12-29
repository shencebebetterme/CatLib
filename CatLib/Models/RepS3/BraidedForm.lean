/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:52:01 +08:00
-/
module

public import CatLib.Models.RepS3.Hexagon
public import CatLib.Models.RepS3.NormalForm

/-! # The inverse hexagon detects the untwisted tensor class

The same three-plane recoupling appears in the hexagons for a braiding
and for the reverse braiding. Multiplying the two equations forces its
square to be one. Its cube is already one by the pentagon.
-/

@[expose] public section
namespace CatLib.RepS3.Symbols
open FSymbol
set_option maxHeartbeats 1200000

variable {z : ℂ} {R S : Cross}

private theorem unit_output (hz : z ≠ 0) (h : HexagonForward (symbol z) R) :
    R 2 2 2 ^ 2 = z * R 2 2 0 := by
  have q := h 2 2 2 0 2 2
  norm_num [Fin.sum_univ_three, symbol, numerator, Orthogonal.paths, Orthogonal.allows,
    Term.eval] at q
  apply mul_right_cancel₀ hz
  linear_combination -q

theorem untwisted (hz : z ^ 3 = 1) (h : HexagonForward (symbol z) R)
    (h' : HexagonForward (symbol z) S) (i : IsInverseBraiding N R S) :
    z = 1 := by
  have nz := phase_ne_zero ⟨z,hz⟩
  have x : R 2 2 0 * S 2 2 0 = 1 := (i 2 2 0).trans (ite_eq_left (by decide))
  have y : R 2 2 2 * S 2 2 2 = 1 := (i 2 2 2).trans (ite_eq_left (by decide))
  have sq : z ^ 2 = 1 := by
    calc
      _ = (z * R 2 2 0) * (z * S 2 2 0) := by rw [mul_mul_mul_comm, x, mul_one, pow_two]
      _ = _ := by rw [← unit_output nz h, ← unit_output nz h', ← mul_pow, y, one_pow]
  rwa [pow_succ, sq, one_mul] at hz

/-- The two hexagons force the ordinary tensor associator and exactly
one exchange parameter. The scalar on the plane summand in its own
square determines every other crossing. -/
theorem braidedForm (hz : z ^ 3 = 1) (h : HexagonForward (symbol z) R)
    (h' : HexagonForward (symbol z) S) (i : IsInverseBraiding N R S)
    (support : ∀ a b c, ¬N a b c → R a b c = 0)
    (l : ∀ a, R 0 a a = 1) (r : ∀ a, R a 0 a = 1) :
    z = 1 ∧ R 2 2 2 ^ 3 = 1 ∧ R = exchange (R 2 2 2) := by
  obtain rfl := untwisted hz h h' i
  have nz : R 1 2 2 ≠ 0 := left_ne_zero_of_mul
    (show R 1 2 2 * S 2 1 2 ≠ 0 by rw [i, ite_eq_left (by decide)]; exact one_ne_zero)
  have u := h 1 2 2 0 2 2
  have v := h 1 2 2 2 2 2
  have w := h 2 2 2 2 2 2
  have y := h 2 1 2 1 2 0
  have a := h 2 2 2 2 0 2
  norm_num [Fin.sum_univ_three, symbol, numerator, Orthogonal.paths, Orthogonal.allows,
    plane, Term.eval, r] at u v w y a
  have V : R 1 2 2 = -1 := by
    apply mul_left_cancel₀ nz
    linear_combination v
  have W : R 2 1 2 = -1 := by linear_combination 2 * w
  have X : R 2 2 0 = R 2 2 2 ^ 2 := by
    simpa only [one_mul] using (unit_output one_ne_zero h).symm
  rw [V] at u
  rw [W,X] at y a
  refine ⟨rfl,by linear_combination -a,?_⟩
  funext b c d
  by_cases p : N b c d
  · fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact (absurd p (by decide)) |
        norm_num [u,V,W,X,y,l,r,exchange,crossing,N,Orthogonal.allows,Term.eval]
  · rw [support _ _ _ p, supported_exchange _ _ _ _ p]

end CatLib.RepS3.Symbols
