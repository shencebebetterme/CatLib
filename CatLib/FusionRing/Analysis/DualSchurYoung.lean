/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:04:05 +08:00
-/
module

public import CatLib.FusionRing.Analysis.PositiveYoung
public import CatLib.FusionRing.Analysis.FourierVerlinde

/-! # Young bounds from dual Schur positivity

For dual Schur convolution the trace-norm estimate holds with constant
one if either input is normal, and two on arbitrary inputs. In particular
dual Schur and dual Young are equivalent in the commutative case.
See Liu–Palcoux–Wu, Propositions 5.4 and 5.13 and inequality (7).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {P : FusionBialgebra I A} {x y p q : A}
local notation "t" => P.trace
local notation "D" => P.dualConvolution
local notation "s" => P.trace_positive.schatten

namespace DualSchur
variable (h : P.DualSchur)
include h

theorem projection_one (hp : IsStarProjection p) (hq : IsStarProjection q) :
    s 1 (D p q) = (t p).re * (t q).re := by
  rw [(P.trace_positive.schatten_one_eq_re).mpr (h.positive (.projection hp) (.projection hq)),
    P.trace_dualConvolution,Complex.mul_re,
    ← (Complex.nonneg_iff.mp (show 0 ≤ t p from by
      have a := P.trace_positive.square_nonneg p
      rwa [show star p = _ from hp.isSelfAdjoint,hp.isIdempotentElem.eq] at a)).2,
    zero_mul,sub_zero]

theorem dualInfinity_two : P.DualInfinity 2 :=
  (P.dual_one_iff_infty (by norm_num : (0 : ℝ) ≤ 2)).mp h.dualOne_two

theorem dualYoung (comm : ∀ u v : A, u*v = v*u) : P.DualYoung := by
  apply P.dualYoung_of_one
  intro u v
  rw [one_mul]
  exact h.normal_left (comm _ _) v

end DualSchur

theorem commutative_young_iff_schur (comm : ∀ u v : A, u*v = v*u) :
    P.DualYoung ↔ P.DualSchur := ⟨P.dualSchur_of_young,fun h => h.dualYoung comm⟩

theorem dualYoung_of_selfDual (d : P.toFourierPair.SelfDual) : P.DualYoung := by
  apply (dualSchur_of_selfDual d).dualYoung
  intro x y
  apply d.toFunctions.injective
  rw [map_mul,map_mul,mul_comm]

end CatLib.FusionBialgebra
