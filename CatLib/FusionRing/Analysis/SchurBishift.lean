/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:43:10 +08:00
-/
module

public import CatLib.FusionRing.Analysis.MinimalSupport
public import CatLib.FusionRing.Analysis.StandardRestriction
public import CatLib.FusionRing.Analysis.FusionSubalgebra

/-! # The bishift criterion under dual Schur positivity

Liu–Palcoux–Wu, Theorem 6.16. The dual Young hypothesis in the
paper implies dual Schur, which already suffices. Multiplicativity
of the original atom weights is not needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {P : FusionBialgebra I A} {x : I → ℂ}

namespace DualSchur
variable (h : P.DualSchur)
include h

theorem shifts (hx : P.Minimizer x) :
    P.RightShift (supportProj (P.standard.differences x)) (supportProj x) ∧
      P.DualShift (supportProj (P.standard.differences x)) (P.standard.fourierRange x) := by
  have s := hx.standard h.bound
  have d : Function.support (supportProj x) ⊆ P.standardAtoms :=
    (supportProj_support _).le.trans (hx.standard_support h.bound)
  have b : Function.support (supportProj (P.standard.differences x)) ⊆ P.standardAtoms :=
    (supportProj_support _).le.trans
      (h.standard_closed.convolution d (h.standard_closed.adjoint_mem d))
  exact ⟨h.standard_rightShift b d (s.rightShift P.standard_multiplicative),
    standard_dualShift b (s.dualShift P.standard_multiplicative)⟩

theorem bishift (hx : P.Minimizer x) :
    P.Bishift (supportProj (P.standard.differences x)) x := by
  obtain ⟨d,q⟩ := h.shifts hx
  refine ⟨hx.nonzero,_,_,x,q,d,?_⟩
  have e : x * supportProj x = x :=
    (support_mul_iff (indicator_projection _)).mpr (supportProj_support _).ge
  apply P.fourier.injective
  rw [e,P.fourier_convolution,LinearEquiv.apply_symm_apply,← standard_fourier
    (hx.standard_support h.bound)]
  exact (P.standard.trace_positive.range_mul _).symm

theorem minimizer_iff_bishift :
    P.Minimizer x ↔ ∃ b, P.Bishift b x :=
  ⟨fun a => ⟨_,h.bishift a⟩,fun ⟨_,a⟩ => a.minimizer_of_bound h.bound⟩

end DualSchur

/-- Theorem 6.16 with the hypotheses of the paper. -/
theorem DualYoung.minimizer_iff_bishift (h : P.DualYoung) :
    P.Minimizer x ↔ ∃ b, P.Bishift b x :=
  (P.dualSchur_of_young h).minimizer_iff_bishift

end CatLib.FusionBialgebra
