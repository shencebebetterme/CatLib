/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:53:03 +08:00
-/
module

public import CatLib.FusionRing.Analysis.BasisRays
public import CatLib.FusionRing.Analysis.FourierSum
public import CatLib.FusionRing.Analysis.FusionNorm

/-! # Criterion for the dual Jones projection

Liu, Palcoux and Wu, Proposition 2.35. Under Definition 2.13 the
projection exists exactly when the weights are the operator norms
of the normalized atoms. This is automatic for the construction of
§2.1. The two-point example exhibits the other possibility.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

namespace FusionBialgebra
variable (P : FusionBialgebra I A)

/-- Centrality, minimality and the scalar in the dual Jones assertion.
Minimality is tested even against non-self-adjoint idempotents. -/
def HasDualJones : Prop :=
  ∃ (c : ℂ) (p : A), 0 < c ∧ P.fourier 1 = c • p ∧ IsStarProjection p ∧
    p ≠ 0 ∧ (∀ x, Commute p x) ∧ (∀ q, q * q = q → q * p = q → q = 0 ∨ q = p) ∧
    P.trace 1 / P.trace p = P.integral 1

theorem mass_pos : 0 < P.integral 1 := by
  rw [← P.weights_integral]
  exact P.weights.mass_pos

theorem mass_eq : P.integral 1 = ∑ i, (P.weight i : ℂ)^2 := by
  simp [P.integral_sum]

theorem trace_one : P.trace 1 = 1 := by
  rw [← P.fusionBasis_trace,← P.fusionBasis.basis_unit,P.fusionBasis.trace_basis,ite_eq_left rfl]

theorem trace_fourier_one : P.trace (P.fourier 1) = 1 := by
  rw [← P.fusionBasis_trace,← P.weights_fourier]
  exact P.weights.sum_trace

theorem multiplicative_iff_norm :
    P.weights.Multiplicative ↔ ∀ i, P.weight i = P.fusionBasis.dimension i := by
  simp_rw [P.fusionBasis.dimension_eq]
  constructor
  · exact fun h => h.unique P.fusionBasis.fpWeights_multiplicative
  · intro e i j
    change P.weight i * P.weight j = ∑ k, P.fusionBasis.coeff i j k * P.weight k
    simp_rw [e]
    exact P.fusionBasis.fpWeights_multiplicative _ _

theorem multiplicative_iff_square :
    P.weights.Multiplicative ↔ ∃ c : ℂ, P.fourier 1 * P.fourier 1 = c • P.fourier 1 := by
  rw [P.weights.multiplicative_iff_square,P.weights_fourier]

theorem dualJones_of_multiplicative (h : P.weights.Multiplicative) : P.HasDualJones := by
  let μ := P.integral 1
  let s := P.fourier 1
  let p := μ⁻¹ • s
  have hm : μ ≠ 0 := P.mass_pos.ne'
  have ht : P.trace p = μ⁻¹ := by
    unfold p s
    rw [map_smul,P.trace_fourier_one,smul_eq_mul,mul_one]
  have hp : p ≠ 0 := fun t => inv_ne_zero hm (ht.symm.trans ((congrArg P.trace t).trans
    (map_zero _)))
  have ss : s * s = μ • s := by
    simpa only [P.weights_fourier,P.weights_integral] using h.sum_square
  have pp : p * p = p := by
    unfold p
    rw [smul_mul_assoc,mul_smul_comm,ss,inv_smul_smul₀ hm]
  refine ⟨μ,p,P.mass_pos,(smul_inv_smul₀ hm s).symm,⟨pp,?_⟩,hp,?_,?_,?_⟩
  · change star (μ⁻¹ • s) = μ⁻¹ • s
    have hμ : star μ = μ := by
      unfold μ
      rw [← P.integral_positive.2.1,star_one]
    have hs : star s = s := by simpa only [P.weights_fourier] using P.weights.sum_star
    rw [star_smul,star_inv₀,hμ,hs]
  · intro x
    have e : s * x = x * s := by simpa only [P.weights_fourier] using (h.sum_central x).eq
    change (μ⁻¹ • s) * x = x * (μ⁻¹ • s)
    rw [smul_mul_assoc,mul_smul_comm,e]
  · intro q hq hqp
    let c := P.integral (P.fourier.symm q)
    have qs : q * s = c • s := by
      simpa only [P.weights_fourier,P.weights_integral] using h.sum_linear q
    have qe : q = c • p := by
      conv_lhs => rw [← hqp]
      unfold p
      rw [mul_smul_comm,qs,smul_comm]
    have e : c^2 = c := by
      apply smul_left_injective ℂ hp
      change c^2 • p = c • p
      rw [qe,smul_mul_assoc,mul_smul_comm,pp,smul_smul,← pow_two] at hq
      exact hq
    rcases eq_zero_or_one_of_sq_eq_self e with z | z
    · left; rw [qe,z,zero_smul]
    · right; rw [qe,z,one_smul]
  · rw [P.trace_one,ht,one_div,inv_inv]

/-- Sharp form of the dual Jones assertion, with no additional
hypotheses on the bialgebra. -/
theorem dualJones_iff : P.HasDualJones ↔ ∀ i, P.weight i = P.fusionBasis.dimension i := by
  rw [← P.multiplicative_iff_norm]
  refine ⟨?_,P.dualJones_of_multiplicative⟩
  rintro ⟨c,p,_,e,hp,_⟩
  exact P.multiplicative_iff_square.mpr ⟨c, by
    rw [e,smul_mul_assoc,mul_smul_comm,show p * p = p from hp.isIdempotentElem]⟩

end FusionBialgebra

/-- The standard extension of a real nonnegative fusion basis satisfies
the original conclusion. -/
theorem FusionAlgebraBasis.fourierPair_dualJones (B : FusionAlgebraBasis I A) :
    B.fourierPair.HasDualJones := by
  apply B.fourierPair.dualJones_of_multiplicative
  apply B.fourierPair.multiplicative_iff_square.mpr
  exact ⟨_,B.fpWeights_multiplicative.sum_square⟩

end CatLib
