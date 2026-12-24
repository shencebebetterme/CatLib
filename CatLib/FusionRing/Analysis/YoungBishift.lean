/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:49:52 +08:00
-/
module

public import CatLib.FusionRing.Analysis.YoungAlignment
public import CatLib.FusionRing.Analysis.SchurBishift

/-! # Young equality and bishifts

For general canonical weights and dual Young, equality at every
triple is equivalent to two bishifts with matching initial and
final Fourier projections. For the standard construction this is
also equivalent to equality at one interior triple. In a commutative
Fourier algebra the two orientations agree, as in the printed
condition in Liu–Palcoux–Wu, Theorem 6.19.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Finset
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.rangeProj
set_option maxHeartbeats 450000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {x y : I → ℂ}

theorem standard_norm_one (hx : Function.support x ⊆ P.standardAtoms) :
    P.standard.lpNorm 1 x = P.lpNorm 1 x := by
  rw [P.standard.lpNorm_one,P.lpNorm_one]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : x i = 0
  · simp [e]
  rw [measure,measure,P.standard_weight,show P.fusionBasis.dimension i = P.weight i from hx e]

variable [FiniteDimensional ℂ A]
local notation "R" => P.trace_positive.rangeProj
local notation "F" => P.fourier

theorem DualSchur.matched_bound (h : P.DualSchur) (e : P.Matched x y) :
    P.lpNorm 1 (P.convolution x y) ≤ P.lpNorm 1 x * P.lpNorm 1 y := by
  have a := e.1.standard_support h.bound
  have b := e.2.1.standard_support h.bound
  rw [← h.standard_convolution a b,← standard_norm_one (h.standard_closed.convolution a b),
    ← standard_norm_one a,← standard_norm_one b]
  exact P.standard.young_one P.standard_multiplicative (by simp) _ _

theorem DualSchur.young_iff_matched (h : P.DualSchur) (nx : x ≠ 0) (ny : y ≠ 0) :
    P.YoungEquality x y ↔ P.Matched x y :=
  ⟨fun e => e.matched h.bound nx ny,fun e => e.equality h.bound (h.matched_bound e)⟩

theorem DualYoung.young_iff_bishifts (h : P.DualYoung) (nx : x ≠ 0) (ny : y ≠ 0) :
    P.YoungEquality x y ↔ (∃ b, P.Bishift b x) ∧ (∃ c, P.Bishift c y) ∧
      R (star (F x)) = R (F y) := by
  rw [(P.dualSchur_of_young h).young_iff_matched nx ny,Matched,
    h.minimizer_iff_bishift,h.minimizer_iff_bishift]

theorem young_bishifts (m : P.weights.Multiplicative) (nx : x ≠ 0) (ny : y ≠ 0) :
    List.TFAE [P.YoungInterior x y,P.YoungEquality x y,
      (∃ b, P.Bishift b x) ∧ (∃ c, P.Bishift c y) ∧ R (star (F x)) = R (F y)] := by
  rw [← minimizer_iff_bishift m,← minimizer_iff_bishift m]
  exact young_extremizers (P.young_of_multiplicative m) nx ny

theorem range_normal {v : A} (h : Commute v (star v)) :
    R (star v) = R v := by
  have k (w z : A) : w*z=z ↔ (1-w)*z = 0 := by rw [sub_mul,one_mul,sub_eq_zero,eq_comm]
  apply P.trace_positive.range_unique (P.trace_positive.range_projection v)
  intro d
  rw [← P.trace_positive.range_mul_iff,k,k]
  have a (w : A) : (P.trace (star (w*star v) * (w*star v))).re =
      (P.trace (star (w*v) * (w*v))).re := by
    rw [star_mul,star_mul,star_star,P.trace_positive.1 (v*star w),
      P.trace_positive.1 (star v*star w),mul_assoc,← mul_assoc (star v),h.symm.eq]
    simp only [mul_assoc]
  constructor
  · intro e
    apply P.trace_positive.zero_of_square_re
    rw [← a,e,mul_zero,map_zero,Complex.zero_re]
  intro e
  apply P.trace_positive.zero_of_square_re
  rw [a,e,mul_zero,map_zero,Complex.zero_re]

theorem young_bishifts_of_normal (m : P.weights.Multiplicative) (nx : x ≠ 0) (ny : y ≠ 0)
    (h : Commute (F x) (star (F x))) :
    List.TFAE [P.YoungInterior x y,P.YoungEquality x y,
      (∃ b, P.Bishift b x) ∧ (∃ c, P.Bishift c y) ∧ P.fourierRange x = P.fourierRange y] := by
  have e := young_bishifts m nx ny
  rw [range_normal (P := P) h] at e
  exact e

end CatLib.FusionBialgebra
