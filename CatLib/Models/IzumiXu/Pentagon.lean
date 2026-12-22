/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:43:44 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols

/-! # The Izumi–Xu pentagon in all multiplicity spaces

The two sides are computed over the eight integer coefficients of a
common numerator. Summation runs over the actual fusion multiplicities.
-/

@[expose] public section
namespace CatLib.IzumiXu
open Coeff

def leftNumerator (a b c d e x p z t : Label) (i j k l m n : ℕ) : R :=
  sumLabels fun y => sum (multiplicity b c y) fun h =>
    sum (multiplicity a y p) fun u => sum (multiplicity y d t) fun v =>
      times (times (numerator a b c p x i j y h u) (numerator a y d e p u k t v n))
        (numerator b c d t y h v z l m)

def rightNumerator (a b c d e x p z t : Label) (i j k l m n : ℕ) : R :=
  sum (multiplicity x z e) fun g =>
    times (numerator x c d e p j k z l g) (numerator a b z e x i g t m n)

private theorem by_label {P : Label → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) :
    ∀ a, P a := by
  intro a
  fin_cases a <;> assumption

set_option maxRecDepth 100000 in
set_option maxHeartbeats 28000000 in
private theorem pentagon_integer : ∀ (a b c d e x : Label) (i : Fin (multiplicity a b x))
    (p : Label) (j : Fin (multiplicity x c p)) (k : Fin (multiplicity p d e))
    (z : Label) (l : Fin (multiplicity c d z)) (t : Label)
    (m : Fin (multiplicity b z t)) (n : Fin (multiplicity a t e)),
    leftNumerator a b c d e x p z t i j k l m n =
      times scale (rightNumerator a b c d e x p z t i j k l m n) := by
  -- Subdivide the integer checks to bound kernel memory on the 45-dimensional block.
  refine by_label ?_ ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine by_label ?_ ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine by_label ?_ ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine by_label ?_ ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine by_label ?_ ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine by_label ?_ ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  intro i
  fin_cases i
  all_goals as_aux_lemma => decide +kernel

/-- The two maps around the pentagon agree on every input and output
multiplicity index, including the 45-dimensional blocks. -/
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
  rw [value_scale] at h
  linear_combination 324 * h

end CatLib.IzumiXu
