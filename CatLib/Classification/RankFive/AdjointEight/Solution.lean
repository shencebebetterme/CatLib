/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:02:26 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEight.Equations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The quadratic invariant of the adjoint level-eight associator

The two vacuum equations give a cubic polynomial for the vacuum
coefficient of label one. The root `-1` contradicts the pentagon on
the label-four channel. The remaining two roots determine all the
other coordinates, including the sign involving the invertible object.
-/

@[expose] public section
namespace CatLib.RankFive.AdjointEight

structure Solved (b c w x y z l d : ℂ) : Prop where
  quadratic : c ^ 2 - 3 * c + 1 = 0
  middle : b = (1 - c) / 2
  left : w = c - 1
  center : x = c
  right : y = 1 - c
  lower : z = 1 - c
  corner : l = 1 - 2 * c
  sign : d = -1

theorem Equations.solve {b c w x y z l d : ℂ} (h : Equations b c w x y z l d)
    (nb : b ≠ 0) (nc : c ≠ 0) (nw : w ≠ 0) (nz : z ≠ 0) :
    Solved b c w x y z l d := by
  have a := h.fourth
  have m := h.middle
  have g := h.generator
  have s := h.square
  have u := h.outer
  field_simp at a m g s u
  have p := (mul_eq_zero.mp a.symm).resolve_left nc
  have xy : 1 = x + y := by
    apply mul_right_cancel₀ nw
    linear_combination h.second
  have hx : x = 1 + w := by linear_combination h.first - xy
  have cw : c * w = c + w := by linear_combination h.fifth + w * hx + w * p
  have cubic : (c + 1) * (c ^ 2 - 3 * c + 1) = 0 := by
    linear_combination 2 * g + (1 - c ^ 2 - c) * m
  have q : c ^ 2 - 3 * c + 1 = 0 := by
    apply (mul_eq_zero.mp cubic).resolve_left
    intro neg
    have e : c = -1 := by linear_combination neg
    rw [e] at cw
    have f : w = 1 / 2 := by linear_combination -(1/2) * cw
    have t := h.third
    rw [f] at t
    have k : z = 3 / 4 := by linear_combination -t
    norm_num [f,k] at s
  have wc : w = c - 1 := by
    have ne : c - 1 ≠ 0 := by
      intro e
      exact nb (by linear_combination -(1/2) * (m + e))
    apply mul_left_cancel₀ ne
    linear_combination cw - q
  have yc : y = 1 - c := by linear_combination -h.first - wc
  have zc : z = 1 - c := by
    have t := h.third
    rw [wc] at t
    linear_combination -t - q
  refine ⟨q, ?_, wc, ?_, yc, zc, ?_, ?_⟩
  · linear_combination -(1/2) * m
  · linear_combination hx + wc
  · linear_combination p - wc
  · rw [zero_mul,zero_mul] at u
    have sign := (mul_eq_zero.mp u.symm).resolve_left (mul_ne_zero (pow_ne_zero _ nw) nb)
    apply mul_left_cancel₀ nz
    linear_combination sign - yc + zc

open Cube

theorem Fixed.solved {P : Data} (h : Fixed P) (r : Rigid P) :
    Solved (b P) (c P) (w P) (x P) (y P) (z P) (l P) (d P) :=
  (h.equations r).solve r.b_ne r.c_ne r.w_ne r.z_ne

end CatLib.RankFive.AdjointEight
