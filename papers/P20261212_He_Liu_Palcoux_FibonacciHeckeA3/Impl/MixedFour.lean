/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A congruence proof of the shading test in Theorem 8.3

The coefficients of the exceptional dimensions force the vectors
`(a,b)` to lie on one of two lines modulo three. On the diagonal line
a quadratic estimate forces a point `(1,1)`. The basic odd generator
acts by multiplication by `φ²`, interchanging the two lines. This avoids
enumerating the fifteen multisets of six pairs.
-/

@[expose] public section
namespace CatLib.MoritaClassification.MixedFour
open Finset
set_option maxHeartbeats 800000

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Two columns of simple functor multiplicities. The last condition
uses only divisibility of the golden-ratio coefficients of the
exceptional simples. -/
structure Columns (I : Type*) [Fintype I] where
  a : I → ℕ
  b : I → ℕ
  card : Fintype.card I = 6
  pos : ∀ i, 0 < a i + b i
  xx : ∑ i, a i ^ 2 = 42
  xy : ∑ i, a i * b i = 66
  yy : ∑ i, b i ^ 2 = 108
  pair : ∀ i j, 3 ∣ 2 * (a i * b j + b i * a j + b i * b j)

namespace Columns
variable (P : Columns I) (Q : Columns J)

def HasMinimum : Prop := ∃ i, P.a i = 1 ∧ P.b i = 1

theorem diagonal_of_nonzero (i : I) (nz : (P.b i : ZMod 3) ≠ 0) (j : I) :
    (P.a j : ZMod 3) = P.b j := by
  have h (x y) : (2 : ZMod 3) *
      (P.a x * (P.b y : ZMod 3) + P.b x * (P.a y : ZMod 3) + P.b x * (P.b y : ZMod 3)) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ 3).mpr (P.pair x y)
  exact (show ∀ a b c d : ZMod 3, b ≠ 0 → 2 * (a*b + b*a + b*b) = 0 →
    2 * (a*d + b*c + b*d) = 0 → c = d by decide) _ _ _ _ nz (h i i) (h i j)

private theorem estimate (a b : ℕ) (pos : 0 < a + b) (mod : (a : ZMod 3) = b)
    (ne : ¬ (a = 1 ∧ b = 1)) :
    36 ≤ 53 * (a : ℤ)^2 - 64 * ((a : ℤ)*b) + 20 * (b : ℤ)^2 := by
  have eq : 53 * (a : ℤ)^2 - 64 * ((a : ℤ)*b) + 20 * (b : ℤ)^2 =
      (7*(a : ℤ) - 4*b)^2 + 4*((a : ℤ)-b)^2 := by ring
  rw [eq]
  have c := (ZMod.natCast_eq_natCast_iff' a b 3).mp mod
  rcases (show a = b ∨ (a : ℤ)-b ≥ 3 ∨ (a : ℤ)-b ≤ -3 by omega) with rfl|g|g
  · have t : 2 ≤ (a : ℤ) := by omega
    nlinarith
  · nlinarith [sq_nonneg (7*(a : ℤ) - 4*b)]
  · nlinarith [sq_nonneg (7*(a : ℤ) - 4*b)]

/-- A single nonzero second coordinate modulo three forces a simple of
weight `1 + φ`. -/
theorem minimum_iff : P.HasMinimum ↔ ∃ i, (P.b i : ZMod 3) ≠ 0 := by
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,by rw [hi]; decide⟩
  rintro ⟨i,nz⟩
  by_contra bad
  have bound := sum_le_sum (s := univ) (fun j _ =>
    estimate _ _ (P.pos j) (P.diagonal_of_nonzero i nz j) (fun t => bad ⟨j,t⟩))
  have x : ∑ j, (P.a j : ℤ)^2 = 42 := by exact_mod_cast P.xx
  have y : ∑ j, (P.a j : ℤ)*P.b j = 66 := by exact_mod_cast P.xy
  have z : ∑ j, (P.b j : ℤ)^2 = 108 := by exact_mod_cast P.yy
  rw [sum_const, card_univ, P.card, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, x, y, z] at bound
  norm_num at bound

theorem diagonal (h : P.HasMinimum) (j : I) : (P.a j : ZMod 3) = P.b j := by
  obtain ⟨i,hi⟩ := P.minimum_iff.mp h
  exact P.diagonal_of_nonzero i hi j

theorem zero (h : ¬ P.HasMinimum) (i : I) : (P.b i : ZMod 3) = 0 :=
  by_contra fun ne => h (P.minimum_iff.mpr ⟨i,ne⟩)

theorem first_nonzero : ∃ i, (P.a i : ZMod 3) ≠ 0 := by
  by_contra! all
  have d : 9 ∣ ∑ i, P.a i ^ 2 := by
    apply dvd_sum
    intro i _
    exact pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (all i)) 2
  rw [P.xx] at d
  exact (by decide : ¬ 9 ∣ 42) d

/-- The multiplicity matrix of precomposition by the basic odd object. -/
def Related : Prop :=
  ∀ i, ∃ f : J → ℕ, ∑ j, f j * Q.a j = P.a i + P.b i ∧
    ∑ j, f j * Q.b j = P.a i + 2 * P.b i

/-- Exactly one of the two shadings has a minimum of weight `1 + φ`. -/
theorem opposite (h : P.Related Q) : P.HasMinimum ↔ ¬ Q.HasMinimum := by
  constructor
  · rintro ⟨i,ai,bi⟩ q
    obtain ⟨f,x,y⟩ := h i
    have z : ((∑ j, f j * Q.a j : ℕ) : ZMod 3) = ↑(∑ j, f j * Q.b j : ℕ) := by
      simp only [Nat.cast_sum, Nat.cast_mul, Q.diagonal q]
    rw [x,y,ai,bi] at z
    exact (by decide : ¬ ((↑(1+1 : ℕ) : ZMod 3) = ↑(1+2*1 : ℕ))) z
  · intro q
    by_contra p
    obtain ⟨i,ne⟩ := P.first_nonzero
    obtain ⟨f,_,y⟩ := h i
    have z := congrArg (Nat.cast : ℕ → ZMod 3) y
    simp only [Nat.cast_sum, Nat.cast_mul, Q.zero q, P.zero p, Nat.cast_add,
      mul_zero, sum_const_zero, add_zero] at z
    exact ne z.symm

end Columns
end CatLib.MoritaClassification.MixedFour
