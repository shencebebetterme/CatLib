/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:22:49 +08:00
-/
module

public import CatLib.Models.RepD10.Symbols
public import CatLib.FusionCategory.FSymbol.Hexagon
import Mathlib.Tactic.LinearCombination

/-! # The two mixed hexagons detect the braidable class

The forward and reverse crossings have reciprocal coefficients with
the inputs exchanged. Pairing the same two mixed hexagons for these
crossings eliminates all of them and leaves the sixth power of the
associator parameter. Its fifth power is already one.
-/

@[expose] public section
namespace CatLib.RepD10.Symbols
open FSymbol
set_option maxHeartbeats 1000000

variable {z : ℂ} {R S : Fin 4 → Fin 4 → Fin 4 → ℂ}

private theorem mixed (h : HexagonForward (symbol z) R) :
    R 2 2 3 * R 2 3 3 = -R 2 3 2 * z ^ 3 ∧ R 3 2 2 * R 3 3 2 = -R 3 2 3 := by
  have a := h 2 2 3 2 3 3
  have b := h 3 2 3 3 2 2
  have u : symbol z 2 2 3 2 3 3 = 1 := by
    change RootTerm.eval z (⟨2,0⟩ : Term) / 2 = 1
    norm_num
  have v : symbol z 2 3 2 2 3 3 = -z ^ 3 := by
    change RootTerm.eval z (⟨-2,3⟩ : Term) / 2 = _
    norm_num
    ring
  have w : symbol z 3 2 3 3 2 2 = -1 := by
    change RootTerm.eval z (⟨-2,0⟩ : Term) / 2 = _
    norm_num
  have x : symbol z 2 3 3 3 2 2 = 1 := by
    change RootTerm.eval z (⟨2,0⟩ : Term) / 2 = _
    norm_num
  simp (disch := decide +kernel) only [Fin.sum_univ_four, (supported z).eq_zero,
    u, v, w, x, mul_zero, zero_mul, zero_add, add_zero] at a b
  exact ⟨by linear_combination -a,by linear_combination -b⟩

theorem untwisted (hz : z ^ 5 = 1) (h : HexagonForward (symbol z) R)
    (h' : HexagonForward (symbol z) S) (i : IsInverseBraiding N R S) : z = 1 := by
  obtain ⟨a,b⟩ := mixed h
  obtain ⟨a',b'⟩ := mixed h'
  have i₂ : R 2 2 3 * S 2 2 3 = 1 := (i 2 2 3).trans (ite_eq_left (by decide))
  have i₃ : R 3 3 2 * S 3 3 2 = 1 := (i 3 3 2).trans (ite_eq_left (by decide))
  have pair (x : Fin 4) (hx : N 2 3 x) (hy : N 3 2 x) :
      (R 2 3 x * S 2 3 x) * (R 3 2 x * S 3 2 x) = 1 := by
    rw [mul_comm (R 3 2 x),mul_mul_mul_comm,mul_comm (S 2 3 x),i,i,
      ite_eq_left hx,ite_eq_left hy,one_mul]
  have first : R 2 3 3 * S 2 3 3 = R 2 3 2 * S 2 3 2 * z ^ 6 := by
    rw [← one_mul (R 2 3 3 * S 2 3 3), ← i₂, mul_mul_mul_comm, a, a']
    ring
  have second : R 3 2 2 * S 3 2 2 = R 3 2 3 * S 3 2 3 := by
    rw [← mul_one (R 3 2 2 * S 3 2 2), ← i₃, mul_mul_mul_comm, b, b', neg_mul_neg]
  have sixth : z ^ 6 = 1 := by
    calc
      _ = (R 2 3 2 * S 2 3 2 * (R 3 2 2 * S 3 2 2)) * z ^ 6 := by
        rw [pair 2 (by decide) (by decide), one_mul]
      _ = _ := by
        rw [mul_right_comm, ← first, second, pair 3 (by decide) (by decide)]
  rwa [pow_succ, hz, one_mul] at sixth

end CatLib.RepD10.Symbols
