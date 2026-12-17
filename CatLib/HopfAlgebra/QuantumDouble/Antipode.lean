/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:24:06 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.AntipodeCoalgebra
public import CatLib.HopfAlgebra.QuantumDouble.Coproduct
public import CatLib.HopfAlgebra.QuantumDouble.DualMap
public import CatLib.HopfAlgebra.Transport

/-! # The antipode on the factors of the quantum double (EGNO 7.14.8(ii))

Each family of generators is a bialgebra map into the reconstructed Hopf
algebra. Uniqueness of the convolution inverse identifies the restriction
of the antipode with the antipode on each source.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Coalgebra HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

attribute [local instance] dualCopHopfAlgebra

/-- The second factor carries the reversed dual coproduct. -/
def ofDualBialgebra : D →ₐc[k] reconstructed k H :=
  BialgHom.ofAlgHom (ofDual k H) (AlgHom.ext (counit_ofDualLinear k H))
    (AlgHom.ext fun φ => by
      change TensorProduct.map (ofDualLinear k H) (ofDualLinear k H) (comul (R := k) φ) =
        comul (R := k) (ofDualLinear k H φ)
      rw [dualCop_comul, comul_ofDualLinear])

@[simp] theorem ofDualBialgebra_apply (φ : D) :
    ofDualBialgebra k H φ = ofDual k H φ := rfl

/-- The antipode restricts to the given antipode on `H`. -/
@[simp] theorem antipode_ofAlgebra (h : H) :
    antipode k (ofAlgebra k H h) = ofAlgebra k H (antipode k h) :=
  antipode_bialgHom (ofBialgebra k H) h

/-- The antipode restricts to the transpose of the inverse antipode on the dual. -/
@[simp] theorem antipode_ofDual (φ : D) :
    antipode k (ofDual k H φ) = ofDual k H (dualCopAntipode k H φ) :=
  antipode_bialgHom (ofDualBialgebra k H) φ

/-- The same restriction in terms of the linear family of generators. -/
@[simp] theorem antipode_ofDualLinear (φ : D) :
    antipode k (ofDualLinear k H φ) = ofDualLinear k H (dualCopAntipode k H φ) :=
  antipode_ofDual k H φ

end CatLib.QuantumDouble
