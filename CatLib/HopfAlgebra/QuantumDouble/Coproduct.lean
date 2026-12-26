/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:18:35 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Generators
public import Mathlib.RingTheory.Bialgebra.Hom
public import CatLib.HopfAlgebra.QuantumDouble.CoproductDual

/-! # Coproduct and counit on the two families of generators (EGNO 7.14.8(ii))

We compute in the Hopf algebra of Definition 7.14.1. Evaluation on pairs
of vectors detects equality in its tensor square. The two calculations
therefore reduce to the actions on a tensor product of central objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor

/-- The ordinary generator acts on the unit by the given counit. -/
@[simp] theorem counit_ofAlgebra (h : H) :
    counit (R := k) (ofAlgebra k H h) = counit (R := k) h := by
  change (FiniteModuleRep.unit k H).ρ h (1 : k) = _
  rw [FiniteModuleRep.unit_ρ_apply, mul_one]

/-- The dual generator acts on the unit by evaluation at the algebra unit. -/
@[simp] theorem counit_ofDualLinear (φ : D) :
    counit (R := k) (ofDualLinear k H φ) = φ.ofConv 1 :=
  dualOperator_unit k H φ

/-- The inclusion of the original algebra carries its coproduct into the double. -/
theorem comul_ofAlgebra (h : H) :
    comul (R := k) (ofAlgebra k H h) =
      TensorProduct.map (ofAlgebra k H).toLinearMap (ofAlgebra k H).toLinearMap
        (comul (R := k) h) := by
  let := (isFiberFunctor k H).finite
  refine FiberEnd.tensor₂_ext k (fiber k H) fun Z W z w => ?_
  refine (FiberEnd.comul_apply k (fiber k H) (ofAlgebra k H h) (X := Z) (Y := W) z w).trans ?_
  rw [TensorProduct.map_map]
  exact FiniteModuleRep.tensor_ρ_apply_tmul Z.1 W.1 h z w

/-- On the dual generators one must take the opposite of transposed multiplication. -/
theorem comul_ofDualLinear (φ : D) :
    comul (R := k) (ofDualLinear k H φ) =
      TensorProduct.map (ofDualLinear k H) (ofDualLinear k H) (dualCopComul k H φ) := by
  let := (isFiberFunctor k H).finite
  refine FiberEnd.tensor₂_ext k (fiber k H) fun Z W z w => ?_
  refine (FiberEnd.comul_apply k (fiber k H) (ofDualLinear k H φ)
    (X := Z) (Y := W) z w).trans ?_
  rw [TensorProduct.map_map]
  exact dualOperator_tensor k H Z W φ z w

/-- The map from the original Hopf algebra, with its coalgebra compatibility. -/
def ofBialgebra : H →ₐc[k] reconstructed k H :=
  BialgHom.ofAlgHom (ofAlgebra k H) (AlgHom.ext (counit_ofAlgebra k H))
    (AlgHom.ext fun h => (comul_ofAlgebra k H h).symm)

@[simp] theorem ofBialgebra_apply (h : H) :
    ofBialgebra k H h = ofAlgebra k H h := rfl

end CatLib.QuantumDouble
