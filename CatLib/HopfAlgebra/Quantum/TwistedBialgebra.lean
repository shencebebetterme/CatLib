/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:41:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistHexagons
public import Mathlib.RingTheory.Bialgebra.Hom

/-! # The bialgebra with coproduct J⁻¹ Δ J -/

@[expose] public section
noncomputable section
namespace CatLib
open TensorProduct TensorLeg Coalgebra

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H

/-- A separate carrier for H with the twisted coproduct. Its algebra is unchanged. -/
def TwistedBy (_J : (H ⊗[k] H)ˣ) := H

namespace TwistedBy
variable (J : (H ⊗[k] H)ˣ)

instance : Ring (TwistedBy J) := inferInstanceAs (Ring H)
instance : Algebra k (TwistedBy J) := inferInstanceAs (Algebra k H)

/-- The cocycle identifies the two conjugations of the iterated coproduct. -/
theorem coassoc (hJ : IsBialgebraTwist k J) (x : H) :
    deltaFirst (conjugateDelta (Δ) J) (conjugateDelta (Δ) J x) =
      deltaLast (conjugateDelta (Δ) J) (conjugateDelta (Δ) J x) := by
  let a := onUnits (deltaFirst (Δ)) J * onUnits (firstTwo (k := k) (H := H)) J
  let b := onUnits (deltaLast (Δ)) J * onUnits (lastTwo (k := k) (H := H)) J
  have hab : a = b := Units.ext (cocycle_legs hJ)
  have h : deltaFirst (Δ) ((Δ) x) = deltaLast (Δ) ((Δ) x) := coassoc_apply (R := k) x
  calc
    _ = (a⁻¹).val * deltaFirst (Δ) ((Δ) x) * a.val := by
      rw [deltaFirst_conjugate, conjugateDelta_apply]
      simp [a, mul_assoc]
    _ = (b⁻¹).val * deltaLast (Δ) ((Δ) x) * b.val := by rw [hab, h]
    _ = _ := by
      rw [deltaLast_conjugate, conjugateDelta_apply]
      simp [b, mul_assoc]

/-- Applying a partial counit to the twist gives the tensor-square identity. -/
theorem counit_legs (hJ : IsBialgebraTwist k J) :
    onUnits (Algebra.TensorProduct.map (ε) (AlgHom.id k H)) J = 1 ∧
      onUnits (Algebra.TensorProduct.map (AlgHom.id k H) (ε)) J = 1 := by
  constructor
  · apply Units.ext
    apply (TensorProduct.lid k H).injective
    exact hJ.counit_left.trans (by simp [Algebra.TensorProduct.one_def])
  · apply Units.ext
    apply (TensorProduct.rid k H).injective
    exact hJ.counit_right.trans (by simp [Algebra.TensorProduct.one_def])

/-- A normalized cocycle twists any bialgebra, with no dimension hypothesis. -/
@[instance_reducible] def bialgebra (hJ : IsBialgebraTwist k J) : Bialgebra k (TwistedBy J) := by
  change Bialgebra k H
  refine Bialgebra.ofAlgHom (conjugateDelta (Δ) J) (ε) ?_ ?_ ?_
  · exact AlgHom.ext (coassoc J hJ)
  · apply AlgHom.ext
    intro x
    let f := Algebra.TensorProduct.map (ε) (AlgHom.id k H)
    have h := (counit_legs J hJ).1
    have h' : f (J⁻¹).val = 1 := congrArg Units.val (show onUnits f J⁻¹ = 1 by rw [map_inv, h, inv_one])
    change f ((J⁻¹).val * (Δ) x * J.val) = (1 : k) ⊗ₜ[k] x
    rw [map_mul, map_mul, h', show f J.val = 1 from congrArg Units.val h, one_mul, mul_one]
    exact rTensor_counit_comul (R := k) x
  · apply AlgHom.ext
    intro x
    let f := Algebra.TensorProduct.map (AlgHom.id k H) (ε)
    have h := (counit_legs J hJ).2
    have h' : f (J⁻¹).val = 1 := congrArg Units.val (show onUnits f J⁻¹ = 1 by rw [map_inv, h, inv_one])
    change f ((J⁻¹).val * (Δ) x * J.val) = x ⊗ₜ[k] (1 : k)
    rw [map_mul, map_mul, h', show f J.val = 1 from congrArg Units.val h, one_mul, mul_one]
    exact lTensor_counit_comul (R := k) x

end TwistedBy
end CatLib
