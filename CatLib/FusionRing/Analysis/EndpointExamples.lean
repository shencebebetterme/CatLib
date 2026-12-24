/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:06:16 +08:00
-/
module

public import CatLib.FusionRing.Analysis.WeightExamples
public import CatLib.FusionRing.Analysis.PositiveFourier

/-! # Two-point tests for the Fourier endpoint estimates

The lower inequality of Theorem 4.6 already fails at `p = q = ∞`
at the intrinsic weights. The constant four of inequality (7) in
Proposition 5.3 fails for small weights allowed by Definition 2.13,
even on a strictly positive inverse Fourier transform.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.TwoPoint
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local irreducible] IsPositiveTrace.schatten

theorem point_op (w : (basis false).Weights) :
    w.bialgebra.trace_positive.schatten 0 (point false) = 1 := by
  have h := point_projection false
  rw [w.bialgebra.trace_positive.schatten_partial (by
    rw [show star (point false) = _ from h.isSelfAdjoint,h.isIdempotentElem.eq,h.isIdempotentElem.eq])
    (fun z => (one_ne_zero : (1:ℂ) ≠ 0) ((point_self _).symm.trans (congrFun z false)))
    (by simp),Real.rpow_zero]

theorem standard_inverse_point : standard.bialgebra.fourier.symm (point false) =
    fun _ => (1/2 : ℂ) := by
  change standard.fourier.symm _ = _
  ext1 i
  rw [standard.inverse_eq]
  change (Module.Basis.ofEquivFun (coefficients false)).repr _ _ / _ = _
  rw [Module.Basis.ofEquivFun_repr_apply]
  cases i <;> norm_num [standard,coefficients,point_apply]

theorem standard_multiplicative : standard.bialgebra.weights.Multiplicative := by
  intro i j
  change standard.bialgebra.weight i * standard.bialgebra.weight j =
    ∑ k, standard.bialgebra.fusionBasis.coeff i j k * standard.bialgebra.weight k
  have e : standard.bialgebra.fusionBasis.basis = table false := by
    apply DFunLike.ext
    exact fun i => (standard.bialgebra.atomBasis_apply i).trans (standard.bialgebra_atom i)
  simp only [FusionAlgebraBasis.coeff,e,product,Module.Basis.repr_self_apply,
    standard.bialgebra_weight]
  cases i <;> cases j <;> norm_num [standard,Fintype.sum_bool]

theorem lower_bound_fails :
    standard.bialgebra.lpNorm 0 (standard.bialgebra.dualFourier (point false)) <
      standard.bialgebra.trace_positive.schatten 0 (point false) := by
  rw [standard.bialgebra.dualFourier_norm,standard_inverse_point,standard.bialgebra.lpNorm_infty,
    point_op]
  norm_num [pi_norm_const]

def tiny : (basis false).Weights where
  value i := if i then 1/10 else 1
  pos i := by cases i <;> norm_num
  dual _ := rfl
  unit := rfl

def sample (i : Bool) : ℂ := if i then 1 else 1/10

theorem sample_image : tiny.bialgebra.fourier sample = (1/5 : ℂ) • point false := by
  change tiny.fourier _ = _
  rw [tiny.fourier_eq,Fintype.sum_bool]
  ext1 i
  cases i <;> norm_num [tiny,basis,sample,entries,point_apply]

theorem sign_norm (w : (basis false).Weights) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    w.bialgebra.trace_positive.schatten a (table false true) = 1 := by
  have e : star (table false true) * table false true = 1 := by
    ext1 i
    cases i <;> simp [entries]
  have n : table false true ≠ 0 := fun z => (one_ne_zero : (1:ℂ) ≠ 0)
    (by simpa [entries] using congrFun z false)
  rw [w.bialgebra.trace_positive.schatten_partial (by rw [mul_assoc,e,mul_one]) n ha,
    e,w.bialgebra.trace_one,Complex.one_re,Real.one_rpow]

theorem sample_convolution : tiny.bialgebra.dualConvolution
    (tiny.bialgebra.fourier sample) (table false true) = table false true := by
  rw [dualConvolution,LinearEquiv.symm_apply_apply]
  apply tiny.bialgebra.fourier.eq_symm_apply.mp
  rw [show table false true = tiny.bialgebra.atom true from (tiny.bialgebra_atom _).symm,
    tiny.bialgebra.inverse_atom,mul_smul_comm,point_mul,
    show sample true = 1 from rfl,one_smul]

/-- The second weight and both operator norms can be evaluated exactly. -/
theorem four_fails :
    ∃ x y, (∀ i, 0 < tiny.bialgebra.fourier.symm x i) ∧
      4 * (tiny.bialgebra.trace_positive.schatten 0 x *
        tiny.bialgebra.trace_positive.schatten 1 y) <
          tiny.bialgebra.trace_positive.schatten 0 (tiny.bialgebra.dualConvolution x y) := by
  refine ⟨tiny.bialgebra.fourier sample,table false true,?_,?_⟩
  · intro i
    rw [LinearEquiv.symm_apply_apply]
    cases i <;> norm_num [sample,Complex.pos_iff]
  rw [sample_convolution,sample_image,tiny.bialgebra.trace_positive.schatten_smul (by simp),
    point_op,sign_norm _ (by simp),sign_norm _ (by simp)]
  norm_num

end CatLib.FusionBialgebra.TwoPoint
