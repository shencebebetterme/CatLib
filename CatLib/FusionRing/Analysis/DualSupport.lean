/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:48:00 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceOrthogonal
public import CatLib.FusionRing.Analysis.DualYoung

/-! # Support of dual convolutions

Remark 5.17 and Theorem 5.21 of Liu–Palcoux–Wu. The support estimate
uses only dual Schur positivity. It requires both inputs to be nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {x y : A}
local notation "t" => P.trace
local notation "D" => P.dualConvolution
local notation "R" => P.trace_positive.rangeProj
local notation "S" => P.trace_positive.size

theorem dualConvolution_one (P : FusionBialgebra I A) (x : A) :
    P.dualConvolution x 1 = P.trace x • (1 : A) := by
  rw [dualConvolution,← P.point_unit,point_mul,map_smul,P.point_unit,
    LinearEquiv.apply_symm_apply,← P.trace_inverse]

theorem conjugate_square (P : FusionBialgebra I A) (hx : IsStarSquare x) :
    IsStarSquare (P.conjugate x) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨P.conjugate u,by rw [P.conjugate_mul,P.conjugate_star]⟩

namespace DualSchur
variable (h : P.DualSchur)
include h

theorem positive (hx : IsStarSquare x) (hy : IsStarSquare y) : IsStarSquare (D x y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact h u v

theorem pairing (hx : IsStarSquare x) (hy : IsStarSquare y) (z : A) :
    t (D x y*z) = t (D (P.conjugate x) z*y) := by
  have k := P.dualConvolution_pair x y z
  rwa [(h.positive hx hy).star_eq,hy.star_eq,P.trace_positive.1 y] at k

variable [FiniteDimensional ℂ A]

theorem range_right (hx : IsStarSquare x) (hy : IsStarSquare y) :
    R (D x (R y)) = R (D x y) := by
  have hr := IsStarSquare.projection (P.trace_positive.range_projection y)
  apply P.trace_positive.range_ext (h.positive hx hr) (h.positive hx hy)
  intro p hp
  rw [h.pairing hx hr,h.pairing hx hy]
  exact P.trace_positive.orthogonal_range (h.positive (P.conjugate_square hx) (.projection hp)) hy

/-- Positive inputs can be replaced by their support projections. -/
theorem range_dualConvolution (hx : IsStarSquare x) (hy : IsStarSquare y) :
    R (D (R x) (R y)) = R (D x y) := by
  rw [h.range_right (.projection (P.trace_positive.range_projection _)) hy,
    P.dualConvolution_comm,h.range_right hy hx,P.dualConvolution_comm]

theorem size_right (nx : x ≠ 0) (y : A) : S y ≤ S (D (R x) (R y)) := by
  have hp := P.trace_positive.range_projection x
  have hq := P.trace_positive.range_projection y
  have hr := P.trace_positive.range_projection (D (R x) (R y))
  have k := (Complex.nonneg_iff.mp (P.trace_positive.positive_pair (.projection hr)
    (h.positive (.projection hp) (.projection hq.one_sub)))).1
  have e : D (R x) (1 - R y) = D (R x) 1 - D (R x) (R y) := by
    rw [dualConvolution,map_sub,mul_sub,map_sub]
    rfl
  rw [e,P.dualConvolution_one,mul_sub,mul_smul_comm,mul_one,P.trace_positive.range_mul,
    map_sub,map_smul,smul_eq_mul,P.trace_dualConvolution,← P.trace_positive.size_cast,
    ← P.trace_positive.size_cast,← P.trace_positive.size_cast,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re] at k
  exact le_of_mul_le_mul_left (sub_nonneg.mp k) (P.trace_positive.size_pos nx)

/-- The dual sum-set estimate. -/
theorem sum_set (nx : x ≠ 0) (ny : y ≠ 0) :
    max (S x) (S y) ≤ S (D (R x) (R y)) := by
  refine max_le ?_ (h.size_right nx y)
  rw [P.dualConvolution_comm]
  exact h.size_right ny x

theorem positive_sum_set (hx : IsStarSquare x) (hy : IsStarSquare y)
    (nx : x ≠ 0) (ny : y ≠ 0) : max (S x) (S y) ≤ S (D x y) := by
  have a := h.sum_set nx ny
  unfold IsPositiveTrace.size at *
  rwa [h.range_dualConvolution hx hy] at a

end DualSchur
end CatLib.FusionBialgebra
