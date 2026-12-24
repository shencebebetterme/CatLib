/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:39:31 +08:00
-/
module

public import CatLib.LinearAlgebra.TracePositiveNorm
public import CatLib.FusionRing.Analysis.ConjugateNorm

/-! # Dual Young bounds and Schur positivity

Propositions 5.7 and 5.8 of Liu–Palcoux–Wu. The endpoint estimates
are equivalent for every nonnegative constant. Constant one implies
the dual Schur property, characterized here by norm multiplicativity
on positive elements.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "t" => P.trace
local notation "D" => P.dualConvolution
local notation "s" => P.trace_positive.schatten

theorem trace_inverse (x : A) : t x = P.fourier.symm x P.unit :=
  (congrArg P.trace (P.fourier.apply_symm_apply x)).symm.trans (P.trace_fourier _)

theorem trace_dualConvolution (x y : A) : t (D x y) = t x * t y := by
  rw [dualConvolution,P.trace_fourier,Pi.mul_apply,P.trace_inverse x,P.trace_inverse y]

theorem dualConvolution_pair (x y z : A) :
    t (star (D x y) * z) = t (star y * D (P.conjugate x) z) := by
  rw [← P.dualFourier_plancherel,← P.dualFourier_plancherel,
    P.dualFourier_convolution,P.dualFourier_convolution,P.conjugate_eq,
    LinearEquiv.apply_symm_apply,star_mul,mul_assoc]

variable [FiniteDimensional ℂ A]

def DualOne (C : ℝ) : Prop := ∀ x y, s 1 (D x y) ≤ C * (s 1 x * s 1 y)

def DualInfinity (C : ℝ) : Prop := ∀ x y, s 0 (D x y) ≤ C * (s 1 x * s 0 y)

def DualYoung : Prop :=
  ∀ (a b r : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
    r ∈ Set.Icc (0 : ℝ) 1 → a+b = 1+r → ∀ x y, s r (D x y) ≤ s a x * s b y

theorem dualYoung_one (h : P.DualYoung) : P.DualOne 1 := by
  intro x y
  rw [one_mul]
  exact h _ _ _ (by simp) (by simp) (by simp) rfl _ _

theorem dual_one_iff_infty {C : ℝ} (hc : 0 ≤ C) : P.DualOne C ↔ P.DualInfinity C := by
  constructor <;> intro h x y <;>
    apply P.trace_positive.schatten_le (by simp) (mul_nonneg hc (mul_nonneg
      (P.trace_positive.schatten_nonneg _ _) (P.trace_positive.schatten_nonneg _ _)))
  · intro z hz
    rw [P.dualConvolution_pair]
    have a := h (P.conjugate x) z
    rw [P.conjugate_norm (by simp)] at a
    rw [sub_zero] at hz
    have k := P.trace_positive.holder (a := 0) (by simp) y (D (P.conjugate x) z)
    rw [sub_zero] at k
    refine k.trans ((mul_le_mul_of_nonneg_left
      (a.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
        (P.trace_positive.schatten_nonneg _ _) hz) hc))
      (P.trace_positive.schatten_nonneg _ _)).trans_eq ?_)
    ring
  · intro z hz
    rw [P.dualConvolution_pair]
    have a := h (P.conjugate x) z
    rw [P.conjugate_norm (by simp)] at a
    rw [sub_self] at hz
    have k := P.trace_positive.holder (a := 1) (by simp) y (D (P.conjugate x) z)
    rw [sub_self] at k
    refine k.trans ((mul_le_mul_of_nonneg_left
      (a.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
        (P.trace_positive.schatten_nonneg _ _) hz) hc))
      (P.trace_positive.schatten_nonneg _ _)).trans_eq ?_)
    ring

theorem positive_product_trace (x y : A) :
    (t (D (star x*x) (star y*y))).re = s 1 (star x*x) * s 1 (star y*y) := by
  rw [P.trace_dualConvolution,Complex.mul_re,
    ← (Complex.nonneg_iff.mp (P.trace_positive.square_nonneg x)).2,zero_mul,sub_zero,
    P.trace_positive.schatten_square,P.trace_positive.schatten_square]

theorem dualSchur_iff_norm :
    P.DualSchur ↔ ∀ x y, s 1 (D (star x*x) (star y*y)) = s 1 (star x*x) * s 1 (star y*y) := by
  rw [DualSchur]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [← P.positive_product_trace,P.trace_positive.schatten_one_eq_re]

theorem dualSchur_of_one (h : P.DualOne 1) : P.DualSchur := by
  apply P.dualSchur_iff_norm.mpr
  intro x y
  refine le_antisymm (by simpa using h (star x*x) (star y*y)) ?_
  rw [← P.positive_product_trace]
  exact P.trace_positive.re_le_schatten _

theorem dualSchur_of_young (h : P.DualYoung) : P.DualSchur :=
  P.dualSchur_of_one (P.dualYoung_one h)

end CatLib.FusionBialgebra
