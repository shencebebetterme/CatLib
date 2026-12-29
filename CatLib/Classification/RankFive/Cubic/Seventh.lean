/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:03:47 +08:00
-/
module

public import CatLib.NumberTheory.CyclicCubicSmall
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # The square root of the normalized dimension

In the cubic spectrum of Palcoux, §13.4 (p. 26), the normalized
global dimension is the square of an integral unit. Its square root
is a polynomial in the normalized dimension itself. We use this to
reconstruct the simple dimensions directly from their square traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CyclicCubic
set_option maxHeartbeats 800000

/-- The normalized dimension in all three embeddings. -/
structure Seventh (O : CyclicCubic.Order) where
  v : Triple
  mem : v ∈ O.toSubring
  trace : tr v = 6
  pair : middle v = 5
  prod : norm v = 1
  big : 2 < v 0

namespace Seventh
variable {O : CyclicCubic.Order} (A : Seventh O)

/-- A unit with square the normalized dimension. -/
def root : Triple := A.v^2 - 5*A.v + 2

def inverse : Triple := 1 + 2*A.root - A.v

theorem root_mem : A.root ∈ O.toSubring :=
  O.add_mem (O.toSubring.sub_mem (O.pow_mem A.mem 2) (O.mul_mem (by simp) A.mem)) (by simp)

theorem inverse_mem : A.inverse ∈ O.toSubring :=
  O.toSubring.sub_mem (O.add_mem O.one_mem (O.mul_mem (by simp) A.root_mem)) A.mem

theorem poly (i : Fin 3) : A.v i^3 - 6*A.v i^2 + 5*A.v i - 1 = 0 := by
  rw [← A.trace,← A.pair,← A.prod]
  exact charpoly _ _

theorem sq (i : Fin 3) : A.root i ^ 2 = A.v i := by
  simp only [root,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Pi.ofNat_apply]
  linear_combination (A.v i - 4) * A.poly i

theorem cubic (i : Fin 3) : A.root i^3 - 2*A.root i^2 - A.root i + 1 = 0 := by
  simp only [root,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Pi.ofNat_apply]
  linear_combination (A.v i^3 - 9*A.v i^2 + 20*A.v i + 1) * A.poly i

theorem mul_inv (i : Fin 3) : A.root i * A.inverse i = 1 := by
  simp only [inverse,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.ofNat_apply]
  rw [← A.sq]
  linear_combination -A.cubic i

theorem top : 2 < A.root 0 := by
  have p : A.v 0 * (A.v 0 - 1) * (A.v 0 - 5) = 1 := by linear_combination A.poly 0
  have w : 5 < A.v 0 := by
    by_contra! f
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (show 0 ≤ A.v 0 by linarith [A.big]) (by linarith [A.big] : 0 ≤ A.v 0 - 1))
      (sub_nonpos.mpr f)]
  simp only [root,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Pi.ofNat_apply]
  nlinarith

theorem independent (a b c : ℤ)
    (rel : (a:ℝ) + b*A.root 0 + c*A.root 0^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  apply O.independent A.root_mem _ a b c rel
  refine (spread_nonneg _).lt_of_ne fun h => ?_
  obtain ⟨f,g⟩ := spread_zero _ h.symm
  have t := A.trace
  unfold tr at t
  rw [← A.sq,← A.sq,← A.sq,← g,← f,A.sq] at t
  linarith [A.big]

theorem inverse_sq (i : Fin 3) : (A.inverse i)^2 * A.v i = 1 := by
  rw [← A.sq i,mul_comm,← mul_pow,A.mul_inv,one_pow]

theorem inverse_pos : 0 < A.inverse 0 := by
  have p := A.top
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ A.root 0) h
  rw [A.mul_inv] at this
  norm_num at this

theorem inverse_trace : squareTrace A.inverse = 5 := by
  have v (i : Fin 3) := A.inverse_sq i
  have g := A.prod
  rw [← A.pair,← one_mul (squareTrace _),← g]
  simp only [norm,squareTrace,tr,Pi.pow_apply,middle]
  linear_combination (A.v 1*A.v 2)*v 0 + (A.v 2*A.v 0)*v 1 + (A.v 0*A.v 1)*v 2

theorem sum_squareTrace {I : Type*} [Fintype I] (x : I → Triple)
    (diag : ∀ i, ∑ a, (x a i)^2 = 7*A.v i) :
    ∑ a, squareTrace (x a * A.inverse) = 21 := by
  have h (i : Fin 3) : ∑ a, (x a i * A.inverse i)^2 = 7 := by
    simp only [mul_pow,← Finset.sum_mul,diag]
    linear_combination 7*A.inverse_sq i
  simp only [squareTrace,tr,Pi.pow_apply,Pi.mul_apply,Finset.sum_add_distrib,h]
  norm_num

private theorem select {x d : ℝ} (hd : 2 < d) (hx : d = A.root 0*x)
    (poly : x^3 + x^2 - 2*x - 1 = 0 ∨ x^3 - x^2 - 2*x + 1 = 0) :
    d = (A.root 0)^2 - A.root 0 ∨ d = (A.root 0)^2 - 1 := by
  let w := A.root 0
  have p : 2 < w := A.top
  have h : w^3 - 2*w^2 - w + 1 = 0 := A.cubic _
  rcases poly with e|e
  · have u : d^3 + w*d^2 - 2*w^2*d - w^3 = 0 := by
      rw [show d = w*x from hx]
      linear_combination w^3 * e
    have v : (d-w^2+w)*(d+1)*(d+w^2-1) = 0 := by
      linear_combination u + (-d + w*(-d-1))*h
    have b := (mul_eq_zero.mp v).resolve_right (by nlinarith)
    have a := (mul_eq_zero.mp b).resolve_right (by linarith)
    left
    change d = w^2 - w
    linarith
  · have u : d^3 - w*d^2 - 2*w^2*d + w^3 = 0 := by
      rw [show d = w*x from hx]
      linear_combination w^3 * e
    have v : (d+w^2-w)*(d-1)*(d-w^2+1) = 0 := by
      linear_combination u + (-d + w*(1-d))*h
    have b := (mul_eq_zero.mp v).resolve_left
      (mul_ne_zero (by nlinarith) (by linarith))
    right
    change d = w^2 - 1
    linarith

theorem simple_options {w : Triple} (m : O.Minimal w) (seven : spread w = 7)
    {x : Triple} (hx : x ∈ O.toSubring) (large : 2 < x 0) :
    let t := squareTrace (x * A.inverse)
    (t = 3 ∧ x 0 = A.root 0) ∨
    (5 ≤ t ∧ t ≠ 7 ∧ (t = 5 → x 0 = (A.root 0)^2 - A.root 0 ∨ x 0 = (A.root 0)^2 - 1)) := by
  have h := O.mul_mem hx A.inverse_mem
  have pos : 0 < (x * A.inverse) 0 := mul_pos (by linarith : 0 < x 0) A.inverse_pos
  have eq : x 0 = A.root 0 * (x * A.inverse) 0 := by
    rw [Pi.mul_apply,mul_left_comm,A.mul_inv,mul_one]
  rcases m.trace_gap seven h pos with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨u,eq.trans (by rw [v,Pi.one_apply,mul_one])⟩
  · exact .inr ⟨u,v,fun t => A.select large eq (m.trace_five seven h t)⟩

end Seventh

end CatLib.RankFive.Cubic
