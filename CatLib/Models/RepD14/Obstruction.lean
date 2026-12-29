/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:19:23 +08:00
-/
module

public import CatLib.Models.RepD14.Symbols
public import CatLib.FusionCategory.FSymbol.Hexagon
import Mathlib.Tactic.LinearCombination

/-! # The braiding obstruction for the dihedral rule of order fourteen

Apply three hexagons to both the forward and reverse crossing.
The two diagonal crossings cancel against their inverses, and the
mixed products must then agree. This forces the sixth power of the
marked parameter to be one, while its seventh power is already one.
-/

@[expose] public section
namespace CatLib.RepD14.Symbols
open FSymbol
set_option maxHeartbeats 1200000

abbrev Cross := Label → Label → Label → ℂ

variable {z : ℂ} {R S : Cross}

private theorem mixed (nz : z ≠ 0) (h : HexagonForward (symbol z) R) :
    R 2 3 4 = R 2 2 3 * R 2 2 3 ∧
    z ^ 3 * R 3 4 2 = R 3 2 4 * R 3 4 3 ∧
    R 4 3 2 = R 4 3 3 * R 4 4 2 := by
  have a := h 2 2 2 4 3 3
  have b := h 3 2 4 2 4 3
  have c := h 4 3 4 2 3 2
  have one (i j k d x y) (e : numerator i j k d x y = ⟨2,0⟩) :
      symbol z i j k d x y = 1 := by norm_num [symbol,e]
  have cube (i j k d x y) (e : numerator i j k d x y = ⟨2,3⟩) :
      symbol z i j k d x y = z ^ 3 := by norm_num [symbol,e]
  simp (disch := decide +kernel) only [Fin.sum_univ_five, (supported z).eq_zero,
    one,cube,mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul] at a b c
  refine ⟨a,b,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 nz)
  linear_combination c

theorem untwisted (hz : z ^ 7 = 1) (h : HexagonForward (symbol z) R)
    (k : HexagonForward (symbol z) S) (i : IsInverseBraiding N R S) : z = 1 := by
  have nz := root_ne_zero ⟨z,hz⟩
  obtain ⟨a,b,c⟩ := mixed nz h
  obtain ⟨a',b',c'⟩ := mixed nz k
  have pair (u v x : Label) (hu : N u v x) (hv : N v u x) :
      (R u v x * S u v x) * (R v u x * S v u x) = 1 := by
    rw [mul_comm (R v u x),mul_mul_mul_comm,mul_comm (S u v x),i,i,
      ite_eq_left hu,ite_eq_left hv,one_mul]
  have diagonal₂ : R 2 2 3 * S 2 2 3 = 1 := (i 2 2 3).trans (ite_eq_left (by decide))
  have diagonal₄ : R 4 4 2 * S 4 4 2 = 1 := (i 4 4 2).trans (ite_eq_left (by decide))
  have p := pair 2 3 4 (by decide) (by decide)
  rw [a,a',mul_mul_mul_comm (R 2 2 3),diagonal₂,one_mul,one_mul] at p
  have q := pair 3 4 2 (by decide) (by decide)
  have r := pair 3 4 3 (by decide) (by decide)
  rw [c,c',mul_mul_mul_comm (R 4 3 3),diagonal₄,mul_one] at q
  have ne : R 4 3 3 * S 4 3 3 ≠ 0 := right_ne_zero_of_mul_eq_one r
  have eq := mul_right_cancel₀ ne (q.trans r.symm)
  have sixth : z ^ 6 = 1 := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one q)
    rw [show 6 = 3 + 3 from rfl,pow_add,mul_mul_mul_comm,b,b',mul_mul_mul_comm,p,
      one_mul,one_mul,eq]
  rwa [pow_succ,sixth,one_mul] at hz

end CatLib.RepD14.Symbols
