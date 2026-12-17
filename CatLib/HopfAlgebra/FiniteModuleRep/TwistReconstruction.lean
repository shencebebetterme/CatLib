/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:44:27 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistClassification
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonPullback
public import CatLib.HopfAlgebra.Quantum.TwistedQuasitriangular

/-! # Reconstruction from a twisted forgetful functor

Changing the tensorator of the forgetful functor by a twist `J` leaves
the endomorphism algebra unchanged. On that algebra the reconstructed
coproduct acts by `J⁻¹ Δ(a) J`. This identifies the twisted Hopf algebra
with the reconstruction used in EGNO 9.9.28.
-/

@[expose] public section
noncomputable section
namespace CatLib.BialgebraTwist
open CategoryTheory FiberEnd FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    (J : BialgebraTwist k A)

local notation "U" => forget k A
local notation "e" => endAlgEquivOfLarge k A

attribute [local instance] finiteAbelianOfLarge FiberEnd.bialgebra

/-- The twisted Hopf algebra acts on the forgetful functor with tensorator
`J`, giving exactly the reconstructed bialgebra. -/
def recovery :
    letI := TwistedBy.hopfAlgebra J.property
    letI := twistMonoidal k A J.val J.property
    TwistedBy J.val ≃ₐc[k] End (U) := by
  letI := TwistedBy.hopfAlgebra J.property
  letI := twistMonoidal k A J.val J.property
  let f : TwistedBy J.val ≃ₐ[k] End (U) := e
  refine BialgEquiv.ofAlgEquiv f (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · change (((e) a).asHom.app (unit k A)).hom (1 : k) =
      Coalgebra.counit (R := k) (A := A) a
    rw [endAlgEquivOfLarge_apply, unit_ρ_apply, mul_one]
  · change TensorProduct.map (e).toLinearMap (e).toLinearMap
      (J.val.inv * Coalgebra.comul (R := k) (A := A) a * J.val.val) = FiberEnd.comul k U ((e) a)
    refine tensor₂_ext k U fun X Y x y => ?_
    rw [comul_apply, TensorProduct.map_map, endEvaluation_comp_endAlgEquivOfLarge,
      endEvaluation_comp_endAlgEquivOfLarge]
    let t : A ⊗[k] A := J.val.inv * Coalgebra.comul (R := k) (A := A) a * J.val.val
    refine (tensorAction_apply_tmul X Y t x y).symm.trans ?_
    unfold t
    rw [map_mul, map_mul]
    exact congrArg (X.tensorAction Y J.val.inv)
      (endAlgEquivOfLarge_apply k A a (tensor X Y)
        (X.tensorAction Y J.val.val (x ⊗ₜ[k] y))).symm

end CatLib.BialgebraTwist
