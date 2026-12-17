/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:34:25 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Hopf

/-! # The ordinary Hopf algebra underlying a commutative quasi-Hopf algebra

The associator is central, hence the coproduct is coassociative. The
triangle identity makes both duality elements units, so that one can
cancel them from the two quasi-antipode identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiAntipode
open TensorProduct QuasiBialgebra
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [CommRing H] [Algebra k H] {Q : QuasiBialgebra k H}
    (s : QuasiAntipode Q)

local notation "sMap" => unopAntipode s.S
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)

theorem isUnit_duality : IsUnit s.α ∧ IsUnit s.β := by
  have aux (t : T₃) :
      contractThree (LinearMap.mulRight k s.β) (sMap) (LinearMap.mulLeft k s.α) t =
      s.α * s.β * contractThree LinearMap.id (sMap) LinearMap.id t := by
    induction t with
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
    | tmul x y =>
      induction y with
      | add y z hy hz => rw [tmul_add, map_add, map_add, hy, hz, mul_add]
      | tmul y z => simp [contractThree_tmul]; ring
  have e := s.triangle
  rw [aux] at e
  constructor
  · rw [mul_assoc] at e
    exact IsUnit.of_mul_eq_one _ e
  · rw [mul_comm s.α, mul_assoc] at e
    exact IsUnit.of_mul_eq_one _ e

theorem cancel_left (x : H) :
    LinearMap.mul' k H (((sMap).rTensor H) (Q.delta x)) = algebraMap k H (Q.counit x) := by
  have aux (t : T₂) : contract (sMap) (LinearMap.mulLeft k s.α) t =
      s.α * LinearMap.mul' k H (((sMap).rTensor H) t) := by
    induction t with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
    | tmul a b => simp; ring
  apply s.isUnit_duality.1.mul_right_inj.mp
  rw [← aux, s.eval_identity, Algebra.smul_def, mul_comm]

theorem cancel_right (x : H) :
    LinearMap.mul' k H (((sMap).lTensor H) (Q.delta x)) = algebraMap k H (Q.counit x) := by
  have aux (t : T₂) : contract (LinearMap.mulRight k s.β) (sMap) t =
      s.β * LinearMap.mul' k H (((sMap).lTensor H) t) := by
    induction t with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
    | tmul a b => simp; ring
  apply s.isUnit_duality.2.mul_right_inj.mp
  rw [← aux, s.coeval_identity, Algebra.smul_def, mul_comm]

/-- Forgetting the associator of a commutative quasi-Hopf algebra
leaves its coproduct, counit and antipode unchanged. -/
@[instance_reducible] def ordinaryHopf : HopfAlgebra k H where
  toBialgebra := Bialgebra.ofAlgHom Q.delta Q.counit
    (AlgHom.ext fun x => by
      change TensorProduct.assoc k H H H (Q.delta.toLinearMap.rTensor H (Q.delta x)) =
        Q.delta.toLinearMap.lTensor H (Q.delta x)
      rw [Q.quasi_coassoc, mul_comm Q.associator.val, mul_assoc, Units.mul_inv, mul_one])
    (AlgHom.ext fun x => by
      apply (TensorProduct.lid k H).injective
      exact (Q.counit_left x).trans (by simp))
    (AlgHom.ext fun x => by
      apply (TensorProduct.rid k H).injective
      exact (Q.counit_right x).trans (by simp))
  antipode := (sMap)
  mul_antipode_rTensor_comul := LinearMap.ext s.cancel_left
  mul_antipode_lTensor_comul := LinearMap.ext s.cancel_right

end CatLib.QuasiAntipode
