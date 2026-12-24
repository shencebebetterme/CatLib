/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:40:42 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceState
public import CatLib.FusionRing.Analysis.DualYoung

/-! # The dimension bound forced by dual Schur positivity

Take the dual convolution square of the standard Perron element.
After normalization it is a state with expectation `dᵢ² / wᵢ` on the
`i`-th normalized atom. Thus dual Schur forces every weight `wᵢ` to
dominate the intrinsic dimension `dᵢ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "d" => P.fusionBasis.dimension
local notation "w" => P.weight

/-- The transform with the same normalized atoms, using their intrinsic dimensions. -/
def standard := P.fusionBasis.fourierPair

theorem standard_multiplicative : P.standard.weights.Multiplicative :=
  P.standard.multiplicative_iff_norm.mpr
    (P.standard.dualJones_iff.mp P.fusionBasis.fourierPair_dualJones)

theorem standard_trace : P.standard.trace = P.trace := P.fusionBasis_trace

theorem standard_atom (i : I) : P.standard.atom i = P.atom i :=
  (P.fusionBasis.fpWeights.bialgebra_atom i).trans (P.atomBasis_apply i)

theorem standard_weight (i : I) : P.standard.weight i = d i :=
  (P.fusionBasis.fpWeights.bialgebra_weight i).trans (P.fusionBasis.dimension_eq i).symm

theorem dim_pos (i : I) : 0 < d i :=
  zero_lt_one.trans_le (P.fusionBasis.dimension_ge_one _)

def perron : A := P.standard.fourier 1

theorem perron_positive : ∃ z : A, P.perron = star z * z := by
  obtain ⟨c,p,hc,e,hp,_⟩ := P.fusionBasis.fourierPair_dualJones
  have l : ((Real.sqrt c.re : ℂ) * Real.sqrt c.re) = c := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Complex.pos_iff.mp hc).1.le]
    exact Complex.ext rfl (Complex.pos_iff.mp hc).2
  refine ⟨(Real.sqrt c.re : ℂ) • p,?_⟩
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,
    show star p = _ from hp.isSelfAdjoint,smul_mul_assoc,mul_smul_comm,
    hp.isIdempotentElem.eq,smul_smul,l]
  exact e

theorem perron_coordinate (i : I) :
    P.fourier.symm P.perron i = ((d i / w i : ℝ) : ℂ) := by
  have e : P.atomBasis.repr P.perron i = (d i : ℂ) := by
    rw [P.fusionBasis.dimension_eq]
    exact P.fusionBasis.fpWeights.sum_coord i
  rw [P.atomBasis_coord] at e
  rw [Complex.ofReal_div,eq_div_iff (P.weight_ne_zero i)]
  exact e

theorem perron_trace : P.trace P.perron = 1 := by
  rw [perron,← P.standard_trace,P.standard.trace_fourier_one]

theorem perron_state (h : P.DualSchur) :
    ∃ v : A, P.trace (v * star v) = 1 ∧
      ∀ i, P.trace (v * star v * P.atom i) = ((d i ^ 2 / w i : ℝ) : ℂ) := by
  obtain ⟨z,hz⟩ := P.perron_positive
  obtain ⟨y,e⟩ := h z z
  rw [← hz] at e
  refine ⟨star y,?_,?_⟩
  · rw [star_star,← e,P.trace_dualConvolution,P.perron_trace,one_mul]
  intro i
  rw [star_star]
  have t := P.trace_atom (star y * y) i
  rw [star_mul,star_star,← e,dualConvolution,LinearEquiv.symm_apply_apply,Pi.mul_apply,
    P.perron_coordinate,star_mul,Complex.star_def,Complex.conj_ofReal] at t
  unfold dualConvolution at e
  rw [e] at t
  rw [t,← Complex.ofReal_mul,← Complex.ofReal_mul]
  have n := (P.weight_pos i).ne'
  congr 1
  field_simp

variable {P} [FiniteDimensional ℂ A]
namespace DualSchur
variable (h : P.DualSchur)
include h

theorem dimension_le (i : I) : d i ≤ w i := by
  obtain ⟨v,hv,t⟩ := P.perron_state h
  have a := P.trace_positive.state_bound hv (P.atom i)
  rw [t,P.atom_op,Complex.norm_of_nonneg (div_nonneg (sq_nonneg _) (P.weight_pos _).le),
    div_le_iff₀ (P.weight_pos i),sq] at a
  exact le_of_mul_le_mul_left a (P.dim_pos i)

theorem bound : P.transform.Bound 1 :=
  (P.fourier_bound_iff 1).mpr fun i => by rw [one_mul]; exact h.dimension_le i

theorem donoho_stark {x : I → ℂ} (n : x ≠ 0) :
    1 ≤ P.size x * P.trace_positive.size (P.fourier x) := by
  simpa using P.donoho_stark_bound zero_le_one h.bound n

end DualSchur
end CatLib.FusionBialgebra
