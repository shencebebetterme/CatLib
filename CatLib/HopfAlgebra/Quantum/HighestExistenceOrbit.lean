/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:17:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerWeights

/-! # Right translates of a matrix coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The orbit under the left coregular action, by right multiplication on the argument. -/
def vacuumOrbit (f : A →ₗ[k] k) : A →ₗ[k] A →ₗ[k] k :=
  (LinearMap.mul k A).flip.compr₂ f

theorem vacuumOrbit_apply (f : A →ₗ[k] k) (x y : A) :
    vacuumOrbit f x y = f (y * x) := rfl

end CatLib.QuantumGroup.Lusztig
