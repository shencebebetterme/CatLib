/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:45:56 +08:00
-/
import CatLib.HopfAlgebra.Heisenberg.Presentation

/-! Compatibility of the Heisenberg action with the internal convolution algebra. -/

noncomputable section
open CatLib CatLib.HeisenbergDouble CatLib.FiniteModuleRep WithConv
open scoped TensorProduct RingTheory.LinearMap

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example : SmashProductPresentation (dualAlgebra k H) (Module.End k (Module.Dual k H)) :=
  presentation k H

example (x : (dualAlgebra k H).V) (h : H) (φ : Module.Dual k H) :
    (presentation k H).normal (x ⊗ₜ[k] h) φ =
      (toConv (dualEquiv k H x) * toConv (φ.comp (LinearMap.mulRight k h))).ofConv := by
  rw [(presentation k H).normal_tmul, Module.End.mul_apply, presentation_left_apply,
    presentation_right_apply]

example (φ : WithConv (Module.Dual k H)) (h : H) :
    includeDual k H φ * includeHopf k H h = HeisenbergDouble.tmul φ.ofConv h :=
  includeDual_mul_includeHopf k H φ h

#print axioms convolutionLeft
#print axioms includeDual_eq_tmul
#print axioms includeHopf_eq_tmul
#print axioms includeDual_mul_includeHopf
#print axioms presentation
#print axioms presentation_left_apply
#print axioms presentation_right_apply
