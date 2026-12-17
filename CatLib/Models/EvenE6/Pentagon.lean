/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenE6.Symbols

/-! # The even E₆ pentagon in all multiplicity spaces

The two sides are computed over the four integer coefficients of a
common numerator. Summation runs over the actual fusion multiplicities.
-/

@[expose] public section
namespace CatLib.EvenE6
open Coeff

def sumLabels (f : Label → Coeff) : Coeff := f 0 + f 1 + f 2

theorem value_sumLabels (f : Label → Coeff) : value (sumLabels f) = ∑ i, value (f i) := by
  simp [sumLabels, value_add, Fin.sum_univ_three, add_assoc]

def leftNumerator (a b c d e x p z t : Label) (i j k l m n : ℕ) : Coeff :=
  sumLabels fun y => sum (multiplicity b c y) fun h =>
    sum (multiplicity a y p) fun u => sum (multiplicity y d t) fun v =>
      times (times (numerator a b c p x i j y h u) (numerator a y d e p u k t v n))
        (numerator b c d t y h v z l m)

def rightNumerator (a b c d e x p z t : Label) (i j k l m n : ℕ) : Coeff :=
  sum (multiplicity x z e) fun g =>
    times (numerator x c d e p j k z l g) (numerator a b z e x i g t m n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem pentagon_integer : ∀ (a b c d e x : Label) (i : Fin (multiplicity a b x))
    (p : Label) (j : Fin (multiplicity x c p)) (k : Fin (multiplicity p d e))
    (z : Label) (l : Fin (multiplicity c d z)) (t : Label)
    (m : Fin (multiplicity b z t)) (n : Fin (multiplicity a t e)),
    leftNumerator a b c d e x p z t i j k l m n =
      times eight (rightNumerator a b c d e x p z t i j k l m n) := by
  decide +kernel

/-- The two maps around the pentagon agree on every input and output
multiplicity index, including the sixteen-dimensional blocks. -/
theorem pentagon (a b c d e x : Label) (i : Fin (multiplicity a b x))
    (p : Label) (j : Fin (multiplicity x c p)) (k : Fin (multiplicity p d e))
    (z : Label) (l : Fin (multiplicity c d z)) (t : Label)
    (m : Fin (multiplicity b z t)) (n : Fin (multiplicity a t e)) :
    (∑ y : Label, ∑ h : Fin (multiplicity b c y), ∑ u : Fin (multiplicity a y p),
      ∑ v : Fin (multiplicity y d t), F a b c p x i j y h u * F a y d e p u k t v n *
        F b c d t y h v z l m) =
    ∑ g : Fin (multiplicity x z e), F x c d e p j k z l g * F a b z e x i g t m n := by
  have h := congrArg value (pentagon_integer a b c d e x i p j k z l t m n)
  simp only [leftNumerator, rightNumerator, value_times, value_sumLabels, value_sum] at h
  simp_rw [F, div_mul_div_comm, ← Finset.sum_div]
  rw [div_eq_div_iff (by norm_num) (by norm_num)]
  rw [show value eight = 8 by norm_num [value, eight]] at h
  linear_combination 64 * h

end CatLib.EvenE6
