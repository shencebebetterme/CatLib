/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:36:38 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Saturation
public import CatLib.FusionRing.Analysis.ShiftDifference

/-! # Constructing a bishift from a minimizer

Liu–Palcoux–Wu, Proposition 6.13, Question 6.15 and Theorem 6.16.
With multiplicative weights the construction needs no positivity or
Young inequality on the dual. Equality forces the difference set to
have exactly the original mass. Its indicator is the biprojection.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {P : FusionBialgebra I A} {x : I → ℂ}

namespace Minimizer
variable (h : P.Minimizer x) (m : P.weights.Multiplicative)
include h m

theorem differences_lower : P.size x ≤ P.size (P.differences x) := by
  have hd : IsStarProjection (supportProj x) := indicator_projection _
  have nd := supportProj_nonzero h.nonzero
  have n : P.adjoint (supportProj x) ≠ 0 := fun e => nd (by
    rw [← P.adjoint_adjoint (supportProj x),e]; simp [adjoint])
  exact (P.size_supportProj x).symm.le.trans (sum_set_left m hd (P.adjoint_projection hd) n)

theorem range_square :
    star (P.inverseRange x) * P.inverseRange x =
      ((P.trace_positive.size (P.fourier x) ^ 2 : ℝ) : ℂ) • supportProj (P.differences x) := by
  let z := P.inverseRange x
  let r := P.trace_positive.size (P.fourier x)
  let b := supportProj (P.differences x)
  have nn : 0 ≤ ((r^2 : ℝ) : ℂ) • b := by
    intro i
    exact mul_nonneg (Complex.zero_le_real.mpr (sq_nonneg r)) (indicator_nonneg _ i)
  have a : ((r^2 : ℝ) : ℂ) • b ≤ star z * z := by
    intro i
    rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.star_apply,Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    by_cases n : P.differences x i ≠ 0
    · rw [show b i = 1 from indicator_eq_one.mpr n,mul_one]
      exact le_of_eq (congrArg (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) (h.saturated m n).symm)
    rw [show b i = 0 from of_not_not (fun t => n (supportProj_ne.mp t)),mul_zero]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  symm
  apply P.eq_of_lpNorm_one nn a
  apply le_antisymm (P.lpNorm_one_mono nn a)
  rw [P.lpNorm_one_smul (sq_nonneg _),P.inverseRange_square]
  change r ≤ P.size (P.differences x) * r ^ 2
  calc
    _ = P.size x * r ^ 2 := by rw [sq,← mul_assoc,show P.size x * r = 1 from h,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.differences_lower m) (sq_nonneg _)

theorem differences_size : P.size (P.differences x) = P.size x := by
  have nn : P.fourier x ≠ 0 :=
    fun e => h.nonzero (P.fourier.injective (e.trans (map_zero _).symm))
  let r := P.trace_positive.size (P.fourier x)
  have e := P.inverseRange_square x
  rw [h.range_square m,P.lpNorm_one_smul (sq_nonneg _)] at e
  apply mul_right_cancel₀ (pow_pos (P.trace_positive.size_pos nn) 2).ne'
  exact e.trans (show r = P.size x * r ^ 2 by
    rw [sq,← mul_assoc,show P.size x * r = 1 from h,one_mul])

theorem rightShift :
    P.RightShift (supportProj (P.differences x)) (supportProj x) :=
  rightShift_of_difference m (indicator_projection _) (supportProj_nonzero h.nonzero)
    ((h.differences_size m).trans (P.size_supportProj x).symm)

theorem dualShift :
    P.DualShift (supportProj (P.differences x)) (P.fourierRange x) := by
  have hb := (h.rightShift m).base
  refine ⟨hb,P.fourierRange_projection _,?_,(dual_fixed_iff hb).mpr ?_⟩
  · apply mul_left_cancel₀ (P.size_ne hb.nonzero)
    rw [hb.uncertainty,P.size_supportProj,h.differences_size m]
    change _ = _ * P.trace (P.trace_positive.rangeProj (P.fourier x))
    rw [← P.trace_positive.size_cast,← Complex.ofReal_mul,
      show P.size x * P.trace_positive.size _ = 1 from h,Complex.ofReal_one]
  intro i n
  by_contra a
  have e := congrFun (h.range_square m) i
  rw [Pi.mul_apply,Pi.star_apply,Pi.smul_apply,of_not_not a,smul_zero] at e
  exact mul_ne_zero (star_ne_zero.mpr n) n e

theorem bishift : P.Bishift (supportProj (P.differences x)) x := by
  refine ⟨h.nonzero,P.fourierRange x,supportProj x,x,h.dualShift m,h.rightShift m,?_⟩
  have e : x * supportProj x = x := (support_mul_iff (indicator_projection _)).mpr
    (supportProj_support _).ge
  rw [e]
  exact (P.inverseRange_fixed x).symm

theorem projection_shift (hp : IsStarProjection x) :
    P.RightShift (supportProj (P.differences x)) x := by
  simpa only [supportProj_eq hp] using h.rightShift m

end Minimizer

theorem minimizer_iff_bishift (m : P.weights.Multiplicative) :
    P.Minimizer x ↔ ∃ b, P.Bishift b x :=
  ⟨fun h => ⟨_,h.bishift m⟩,fun ⟨_,h⟩ => h.minimizer m⟩

end CatLib.FusionBialgebra
