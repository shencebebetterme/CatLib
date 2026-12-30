/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.HopfExtension
public import CatLib.HopfAlgebra.Cohomology.Step.Acyclic

@[expose] public section
open CatLib

/-!
# Right projectivity over a Hopf subalgebra

By the theorem of Nichols and Zoeller a finite-dimensional Hopf algebra is a finite projective
right module over the image of another one.

## Main statements

* `HopfCohomology.isRightProjective_of_injective`: the dual basis.
-/

noncomputable section

universe u

namespace CatLib.HopfCohomology

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H]

/-- **An injective homomorphism of finite-dimensional Hopf algebras makes the larger one
projective on the right over the smaller one.** -/
theorem isRightProjective_of_injective (j : K →ₐc[k] H) (hj : Function.Injective j) :
    IsRightProjective (j : K →ₐ[k] H) := by
  set R := (j : K →ₐ[k] H).range
  let : Module Kᵐᵒᵖ H := Module.compHom H (AlgHom.op (j : K →ₐ[k] H)).toRingHom
  have := (hopf_image_freeness k j).2.2.1
  have : FiniteDimensional k R.op :=
    FiniteDimensional.of_injective R.op.val.toLinearMap Subtype.val_injective
  have : Module.Finite R.op H := Module.Finite.of_restrictScalars_finite k R.op H
  let e : Kᵐᵒᵖ ≃ₐ[k] R.op :=
    (AlgEquiv.op (AlgEquiv.ofInjective (j : K →ₐ[k] H) hj)).trans R.mopAlgEquivOp
  let b := (Module.Free.chooseBasis R.op H).mapCoeffs e.symm.toRingEquiv
    (fun c x => congrArg (fun c : R.op => c • x) (e.apply_symm_apply c))
  have : Module.Finite Kᵐᵒᵖ H := Module.Finite.of_basis b
  have : Module.Projective Kᵐᵒᵖ H := Module.Projective.of_basis b
  exact IsRightProjective.of_projective _ fun a h => rfl

end CatLib.HopfCohomology
