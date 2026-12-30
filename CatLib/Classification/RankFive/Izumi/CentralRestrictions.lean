/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:32:56 +08:00
-/
module

public import CatLib.Models.RankFive.Dimension
public import CatLib.NumberTheory.CodegreeNorm

/-! # Restriction data for the equivariantized Izumi–Xu table

The labels are the unit, the involution, the two-dimensional simple and the
two simples of dimension `3 + 2√3`. The two characters of formal codegree four
detect the differences within the first and last pairs. We keep their
normalized S entries real, so that the cubic Verlinde coefficient below
can be estimated without choices of phases.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open scoped Classical

/-- Common dimension of the last two simples. -/
def heavyDim : ℝ := 3 + 2 * Real.sqrt 3

/-- Global dimension, factored for the quadratic Galois action. -/
def mass : ℝ := 12 * (1 + heavyDim)

theorem heavyDim_gt : 6 < heavyDim := by
  unfold heavyDim
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem heavyDim_sq : heavyDim^2 = 3 + 6 * heavyDim := by
  unfold heavyDim
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem mass_eq : mass = 48 + 24 * Real.sqrt 3 := by unfold mass heavyDim; ring

abbrev Row := Fin 5 → ℕ

namespace Row

/-- Contribution of the three integral simples to the dimension. -/
def light (r : Row) : ℕ := r 0 + r 1 + 2 * r 2

/-- Total multiplicity of the two larger simples. -/
def heavy (r : Row) : ℕ := r 3 + r 4

def size (r : Row) : ℝ := light r + heavy r * heavyDim

def weight (r : Row) : ℤ := (r 0 : ℤ) - r 1

def difference (r : Row) : ℤ := (r 3 : ℤ) - r 4

/-- The first normalized character of codegree four. -/
def left (r : Row) : ℝ := (weight r + (difference r : ℝ)) / 4

/-- The second normalized character of codegree four. -/
def right (r : Row) : ℝ := (weight r - (difference r : ℝ)) / 4

def cubic (r : Row) : ℝ := left r ^ 2 * right r * mass / size r

def excess (r : Row) : ℤ := difference r ^ 2 - weight r ^ 2

def IsSign (r : Row) : Prop :=
  r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 0 ∧ r 3 = 0 ∧ r 4 = 0

theorem weight_zero_of_pos (r : Row) (h : r 0 * r 1 ≤ 1) (p : 0 < r 0) :
    0 ≤ weight r := by
  have := Nat.le_mul_of_pos_left (r 1) p
  unfold weight
  omega

theorem delta_odd (r : Row) (h : heavy r % 2 = 1) : difference r ≠ 0 := by
  unfold heavy at h
  unfold difference
  omega

end Row

open Row

/-- Consequences of induction, the signed Galois permutation and Verlinde's formula
used by the restriction argument. The two distinguished labels correspond to
the two characters of formal codegree four. -/
structure Profile (L : Type*) [Fintype L] where
  row : L → Row
  unit : L
  plus : L
  minus : L
  unit_row : light (row unit) = 1 ∧ heavy (row unit) = 0 ∧ weight (row unit) = 1
  plus_row : light (row plus) = 3 ∧ heavy (row plus) = 3 ∧ weight (row plus) = 1
  minus_row : light (row minus) = 3 ∧ heavy (row minus) = 3 ∧ weight (row minus) = 1
  symmetry : difference (row plus) + difference (row minus) = 0
  cross : ∀ z, row z 0 * row z 1 ≤ 1
  norm : ∑ z, weight (row z) ^ 2 = 8
  norm' : ∑ z, difference (row z) ^ 2 = 8
  vacuum : ∑ z, weight (row z) * row z 0 = 4
  doublet : ∑ z, weight (row z) * row z 2 = 0
  orthogonal : ∑ z, weight (row z) * difference (row z) = 0
  mate : ∀ z, 0 < light (row z) → ∃ t,
    light (row t) = light (row z) ∧ heavy (row t) + heavy (row z) = 2 * light (row z) ∧
    weight (row t) = weight (row z) ∧ difference (row t) = difference (row z)
  no_small : ∀ z, row z 0 = 0 → row z 1 = 1 → row z 2 = 1 → 0 < heavy (row z)
  left_integral : ∀ z, IsIntegral ℤ ((left (row z) * mass / size (row z) : ℝ) : ℂ)
  right_integral : ∀ z, IsIntegral ℤ ((right (row z) * mass / size (row z) : ℝ) : ℂ)
  verlinde : ∃ n : ℕ, (n : ℝ) = ∑ z, cubic (row z)

end CatLib.RankFive.Izumi
