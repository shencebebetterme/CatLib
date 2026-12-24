/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:33:53 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DonohoStark
public import CatLib.FusionRing.Analysis.Shifts
public import CatLib.LinearAlgebra.ProjectionTrace

/-! # Bishifts and their range projections

Liu–Palcoux–Wu, Definitions 6.6 and 6.8, Lemmas 6.7 and 6.9.
The range of a bishift is the function-side shift, and its Fourier
range is the shift in the dual algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

def Bishift (b x : I → ℂ) : Prop :=
  x ≠ 0 ∧ ∃ (q : A) (d y : I → ℂ), P.DualShift b q ∧ P.RightShift b d ∧
    x = P.convolution (P.fourier.symm q) (y*d)

theorem trace_conjugate (q : A) : P.trace (P.conjugate q) = star (P.trace q) := by
  rw [conjugate,P.trace_fourier,Pi.star_apply]
  conv_rhs => rw [← P.fourier.apply_symm_apply q,P.trace_fourier]

theorem projection_conjugate {q : A} (h : IsStarProjection q) :
    IsStarProjection (P.conjugate q) :=
  ⟨show P.conjugate q * P.conjugate q = _ by rw [← P.conjugate_mul,h.isIdempotentElem.eq],
    show star (P.conjugate q) = _ by rw [← P.conjugate_star,show star q = _ from h.isSelfAdjoint]⟩

variable {P} {b d x : I → ℂ} {q : A}

theorem Biprojection.dual_mass (h : P.Biprojection b) : P.size b * (P.trace (P.dualProj b)).re = 1 := by
  have a := congrArg Complex.re h.uncertainty
  simpa using a

theorem Biprojection.dual_nonzero (h : P.Biprojection b) : P.dualProj b ≠ 0 := by
  intro n
  have a := h.uncertainty
  rw [n,map_zero,mul_zero] at a
  exact zero_ne_one a

theorem DualShift.nonzero (h : P.DualShift b q) : q ≠ 0 := by
  intro n
  have a := h.base.uncertainty
  rw [h.mass,n,map_zero,mul_zero] at a
  exact zero_ne_one a

omit [Fintype I] in
theorem support_mul_iff {f : I → ℂ} (hd : IsStarProjection d) :
    f * d = f ↔ Function.support f ⊆ Function.support d := by
  constructor
  · intro h i n e
    apply n
    simpa only [Pi.mul_apply,e,mul_zero] using (congrFun h i).symm
  intro h
  ext1 i
  rw [Pi.mul_apply]
  by_cases n : f i = 0
  · rw [n,zero_mul]
  rw [projection_eq_one hd (h n),mul_one]

theorem dual_fixed_iff (hb : P.Biprojection b) :
    P.dualConvolution q (P.dualProj b) = P.trace (P.dualProj b) • q ↔
      Function.support (P.fourier.symm q) ⊆ Function.support b := by
  rw [← support_mul_iff hb.projection,hb.trace_dual,dualConvolution,dualProj,map_smul,
    LinearEquiv.symm_apply_apply,mul_smul_comm,map_smul,
    (smul_right_injective _ (inv_ne_zero (P.size_ne hb.nonzero))).eq_iff]
  exact P.fourier.eq_symm_apply.symm

theorem DualShift.support (h : P.DualShift b q) :
    Function.support (P.fourier.symm q) ⊆ Function.support b :=
  (dual_fixed_iff h.base).mp h.fixed

theorem DualShift.conjugate (h : P.DualShift b q) : P.DualShift b (P.conjugate q) := by
  refine ⟨h.base,P.projection_conjugate h.projection,?_,(dual_fixed_iff h.base).mpr ?_⟩
  · rw [P.trace_conjugate,← h.mass,← P.trace_positive.2.1,
      show star (P.dualProj b) = _ from h.base.dual_projection.isSelfAdjoint]
  · rw [FusionBialgebra.conjugate,LinearEquiv.symm_apply_apply]
    exact fun i hi => h.support (star_ne_zero.mp hi)

variable [FiniteDimensional ℂ A]

theorem Biprojection.range (h : P.Biprojection b) :
    P.trace_positive.rangeProj (P.fourier b) = P.dualProj b := by
  rw [h.fourier_eq,P.trace_positive.range_smul (P.size_ne h.nonzero),
    P.trace_positive.range_eq h.dual_projection]

theorem Biprojection.minimizer (h : P.Biprojection b) : P.Minimizer b := by
  rw [Minimizer,IsPositiveTrace.size,h.range,h.dual_mass]

omit [FiniteDimensional ℂ A] in
theorem RightShift.bishift (h : P.RightShift b d) :
    P.Bishift b d := by
  refine ⟨h.nonzero,P.dualProj b,d,1,h.base.dualShift,h,?_⟩
  rw [one_mul,dualProj,map_smul,LinearEquiv.symm_apply_apply,P.smul_convolution,h.fixed,
    inv_smul_smul₀ (P.size_ne h.base.nonzero)]

theorem minimizer_of_supports (m : P.transform.Bound 1) (nx : x ≠ 0)
    (hd : IsStarProjection d) (hq : IsStarProjection q) (e : P.size d * (P.trace q).re = 1)
    (l : Function.support x ⊆ Function.support d) (r : q * P.fourier x = P.fourier x) :
    P.Minimizer x ∧ supportProj x = d ∧ P.trace_positive.rangeProj (P.fourier x) = q := by
  have n : P.fourier x ≠ 0 :=
    fun h => nx (P.fourier.injective (h.trans (map_zero _).symm))
  have a := P.size_mono l
  have c := P.trace_positive.size_le_projection hq r
  have k : 1 ≤ P.size x * P.trace_positive.size (P.fourier x) := by
    simpa using P.donoho_stark_bound zero_le_one m nx
  have u : P.size d ≤ P.size x := by
    apply le_of_mul_le_mul_right _ (P.trace_positive.size_pos n)
    exact (mul_le_mul_of_nonneg_left c ((P.size_pos nx).le.trans a)).trans
      (e.le.trans k)
  have v : (P.trace q).re ≤ P.trace_positive.size (P.fourier x) := by
    apply le_of_mul_le_mul_left _ (P.size_pos nx)
    exact (mul_le_mul_of_nonneg_right a (P.trace_positive.projection_re hq)).trans (e.le.trans k)
  have s := le_antisymm a u
  refine ⟨by rw [Minimizer,s,le_antisymm c v,e],?_,P.trace_positive.range_eq_of_le hq r v⟩
  apply P.eq_of_lpNorm_one (indicator_nonneg _)
    (show supportProj x ≤ d from (supportProj_eq hd) ▸ indicator_le.mpr l)
  exact s.trans (P.size_projection hd)

theorem bishift_supports (m : P.transform.Bound 1) (nx : x ≠ 0)
    (hq : P.DualShift b q) (hd : P.RightShift b d) {y : I → ℂ}
    (e : x = P.convolution (P.fourier.symm q) (y*d)) :
    P.Minimizer x ∧ supportProj x = d ∧ P.trace_positive.rangeProj (P.fourier x) = q := by
  apply minimizer_of_supports m nx hd.projection hq.projection
  · rw [← hd.mass,← hq.mass,hq.base.dual_mass]
  · rw [e]
    have a := P.convolution_support_le (projection_nonneg hd.base.projection)
      (projection_nonneg hd.projection) hq.support
      ((support_mul_iff hd.projection).mp (show y*d*d = y*d by
        rw [mul_assoc,hd.projection.isIdempotentElem.eq]))
    rwa [hd.fixed,support_smul (P.size_ne hd.base.nonzero)] at a
  · rw [e,P.fourier_convolution,LinearEquiv.apply_symm_apply,← mul_assoc,
      hq.projection.isIdempotentElem.eq]

theorem Bishift.minimizer_of_bound (m : P.transform.Bound 1) (h : P.Bishift b x) :
    P.Minimizer x := by
  obtain ⟨nx,_,_,_,hq,hd,e⟩ := h
  exact (bishift_supports m nx hq hd e).1

theorem Bishift.minimizer (m : P.weights.Multiplicative) (h : P.Bishift b x) :
    P.Minimizer x := h.minimizer_of_bound (P.bound_of_multiplicative m)

theorem RightShift.range (m : P.weights.Multiplicative) (h : P.RightShift b d) :
    P.trace_positive.rangeProj (P.fourier d) = P.dualProj b := by
  have e : d = P.convolution (P.fourier.symm (P.dualProj b)) (1*d) := by
    rw [one_mul,dualProj,map_smul,LinearEquiv.symm_apply_apply,P.smul_convolution,h.fixed,
      inv_smul_smul₀ (P.size_ne h.base.nonzero)]
  exact (bishift_supports (P.bound_of_multiplicative m) h.nonzero h.base.dualShift h e).2.2

theorem RightShift.minimizer (m : P.weights.Multiplicative) (h : P.RightShift b d) :
    P.Minimizer d := h.bishift.minimizer m

theorem LeftShift.minimizer (m : P.weights.Multiplicative) (h : P.LeftShift b d) :
    P.Minimizer d := h.opposite m |>.minimizer m

theorem DualShift.inverse_range (m : P.weights.Multiplicative) (h : P.DualShift b q) :
    supportProj (P.fourier.symm q) = b := by
  have n : P.fourier.symm q ≠ 0 :=
    fun e => h.nonzero (P.fourier.symm.injective (e.trans (map_zero _).symm))
  exact (minimizer_of_supports (P.bound_of_multiplicative m) n h.base.projection h.projection
    (by rw [← h.mass,h.base.dual_mass]) h.support (by
      rw [LinearEquiv.apply_symm_apply,h.projection.isIdempotentElem.eq])).2.1

theorem DualShift.minimizer (m : P.weights.Multiplicative) (h : P.DualShift b q) :
    P.Minimizer (P.fourier.symm q) := by
  rw [Minimizer,size,h.inverse_range m,LinearEquiv.apply_symm_apply,
    P.trace_positive.size_projection h.projection,← h.mass,← P.size_projection h.base.projection,
    h.base.dual_mass]

end CatLib.FusionBialgebra
