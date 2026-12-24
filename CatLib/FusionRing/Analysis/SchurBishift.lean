/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:43:10 +08:00
-/
module

public import CatLib.FusionRing.Analysis.BishiftCriterion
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

theorem standard_differences (hx : P.Minimizer x) :
    Function.support (P.standard.differences x) ⊆ P.standardAtoms := by
  have d := (supportProj_support x).le.trans (hx.standard_support h.bound)
  exact h.standard_closed.convolution d (h.standard_closed.adjoint_mem d)

theorem shifts (hx : P.Minimizer x) :
    P.RightShift (supportProj (P.standard.differences x)) (supportProj x) ∧
      P.DualShift (supportProj (P.standard.differences x)) (P.standard.fourierRange x) :=
  hx.shifts_of_standard_differences h.bound (h.standard_differences hx)

theorem bishift (hx : P.Minimizer x) :
    P.Bishift (supportProj (P.standard.differences x)) x :=
  hx.bishift_of_standard_differences h.bound (h.standard_differences hx)

theorem minimizer_iff_bishift :
    P.Minimizer x ↔ ∃ b, P.Bishift b x :=
  ⟨fun a => ⟨_,h.bishift a⟩,fun ⟨_,a⟩ => a.minimizer_of_bound h.bound⟩

end DualSchur

/-- Theorem 6.16 with the hypotheses of the paper. -/
theorem DualYoung.minimizer_iff_bishift (h : P.DualYoung) :
    P.Minimizer x ↔ ∃ b, P.Bishift b x :=
  (P.dualSchur_of_young h).minimizer_iff_bishift

end CatLib.FusionBialgebra
