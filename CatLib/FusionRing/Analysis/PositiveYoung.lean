/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:14:45 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveContraction
public import CatLib.FusionRing.Analysis.DiagonalBound
public import CatLib.FusionRing.Analysis.DualSupport

/-! # Positivity tests and dual Young bounds

The normalized diagonal is unital and star-preserving. Its positivity
is equivalent to the norm condition of Proposition 5.5, and implies
the whole dual Young property. Dual Schur positivity alone gives
contractivity when one of the two trace-class inputs is positive.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] (P : FusionBialgebra I A)
local notation "s" => P.trace_positive.schatten
local notation "D" => P.dualConvolution

theorem positiveDiagonal_iff_bound : P.PositiveDiagonal ↔ P.DiagonalBound 1 := by
  unfold DiagonalBound
  simp only [one_mul]
  exact P.trace_positive.positive_iff_contraction (P.trace_positive.tensor P.trace_positive)
    P.diagonal P.diagonal_one P.diagonal_star

theorem dualYoung_of_positiveDiagonal (h : P.PositiveDiagonal) : P.DualYoung :=
  P.dualYoung_of_diagonal (P.positiveDiagonal_iff_bound.mp h)

namespace DualSchur
variable {P} (h : P.DualSchur)
include h

theorem positive_infty {x : A} (hx : IsStarSquare x) (y : A) :
    s 0 (D x y) ≤ s 1 x * s 0 y := by
  have e := (P.trace_positive.schatten_one_eq_re).mpr hx
  by_cases n : x = 0
  · simp [n,dualConvolution,P.trace_positive.schatten_zero (a := 0) (by simp),
      P.trace_positive.schatten_zero (a := 1) (by simp)]
  have a := P.trace_positive.schatten_pos 1 n
  have l : (s 1 x : ℂ) = P.trace x := by
    rw [e]
    obtain ⟨v,rfl⟩ := hx
    exact Complex.ext rfl (Complex.nonneg_iff.mp (P.trace_positive.square_nonneg v)).2
  let T := (s 1 x : ℂ)⁻¹ • P.dualProduct x
  have one : T 1 = 1 := by
    change (s 1 x : ℂ)⁻¹ • D x 1 = _
    rw [P.dualConvolution_one,← l,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr a.ne')]
  have pos (p : A) (hp : IsStarProjection p) : IsStarSquare (T p) :=
    (h.positive hx (.projection hp)).smul (inv_nonneg.mpr (Complex.zero_le_real.mpr a.le))
  have k := P.trace_positive.positive_contraction P.trace_positive T one pos y
  change s 0 ((s 1 x : ℂ)⁻¹ • D x y) ≤ _ at k
  rwa [P.trace_positive.schatten_smul (by simp),norm_inv,Complex.norm_of_nonneg a.le,
    inv_mul_le_iff₀ a] at k

theorem positive_one {x : A} (hx : IsStarSquare x) (y : A) :
    s 1 (D x y) ≤ s 1 x * s 1 y := by
  apply P.trace_positive.schatten_le (by simp)
    (mul_nonneg (P.trace_positive.schatten_nonneg _ _) (P.trace_positive.schatten_nonneg _ _))
  intro z hz
  have hp : IsStarSquare (P.conjugate x) := by
    obtain ⟨v,rfl⟩ := hx
    exact ⟨P.conjugate v,by rw [P.conjugate_mul,P.conjugate_star]⟩
  have m := h.positive_infty hp z
  rw [P.conjugate_norm (by simp)] at m
  rw [sub_self] at hz
  rw [P.dualConvolution_pair,mul_comm (s 1 x)]
  have k := P.trace_positive.holder (a := 1) (by simp) y (D (P.conjugate x) z)
  rw [sub_self] at k
  exact k.trans (mul_le_mul_of_nonneg_left (m.trans
    (mul_le_of_le_one_right (P.trace_positive.schatten_nonneg _ _) hz))
    (P.trace_positive.schatten_nonneg _ _))

theorem normal_left {x : A} (hx : Commute (star x) x) (y : A) :
    s 1 (D x y) ≤ s 1 x * s 1 y := by
  rw [P.dualConvolution_comm,mul_comm]
  apply P.trace_positive.normal_bound P.trace_positive (P.dualProduct y) _ hx
  intro p hp
  change s 1 (D y p) ≤ _
  rw [P.dualConvolution_comm,mul_comm,← P.trace_positive.schatten_one_projection hp]
  exact h.positive_one (.projection hp) y

theorem dualOne_two : P.DualOne 2 := by
  intro x y
  rw [← mul_assoc]
  exact P.trace_positive.bound_of_normal P.trace_positive (P.dualProduct x)
    (P.trace_positive.schatten_nonneg _ _)
    (fun z hz => by
      change s 1 (D x z) ≤ _
      rw [P.dualConvolution_comm,mul_comm]
      exact h.normal_left hz x) y

theorem dualYoung_two {a b r : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hr : 0 ≤ r) (e : a+b = 1+r)
    (x y : A) : s r (D x y) ≤ 2 * (s a x * s b y) :=
  P.dual_young_bound (by norm_num) h.dualOne_two ha hb hr e x y

end DualSchur
end CatLib.FusionBialgebra
