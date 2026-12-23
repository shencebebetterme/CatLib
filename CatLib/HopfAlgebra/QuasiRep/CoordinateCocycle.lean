/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:02:53 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CharacterAssociator
public import CatLib.HopfAlgebra.QuasiRep.Hopf
public import CatLib.GroupTheory.AssociatorNormalization

/-! # Normalized three-cocycles on an affine group scheme

The antipode triangles use the universal point over the coordinate
algebra. This works for nonreduced schemes in positive characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorProduct HopfAlgebra QuasiBialgebra WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]
local notation "Δ" => Coalgebra.comul (R:=k) (A:=H)
local notation "ε" => Coalgebra.counit (R:=k) (A:=H)
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)

/-- Regular invertible function on triples satisfying the pentagon.
The outer normalizations follow from the middle one. -/
structure CoordinateCocycle where
  val : (H ⊗[k] (H ⊗[k] H))ˣ
  pentagon : ((Δ).lTensor H |>.lTensor H) val.val * deltaFirst (Δ) val.val =
    ((1:H) ⊗ₜ[k] val.val) * deltaMiddle (Δ) val.val * appendOne val.val
  normalized : (((TensorProduct.lid k H).toLinearMap.comp ((ε).rTensor H)).lTensor H) val.val = 1

namespace CoordinateCocycle
open QuasiBialgebra.Character
variable {k H} (ω : CoordinateCocycle k H)

/-- The coproduct is unchanged because the algebra is commutative. -/
def quasi : QuasiBialgebra k H where
  delta := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := ω.val
  quasi_coassoc x := by
    rw [mul_comm ω.val.val,mul_assoc,Units.mul_inv,mul_one]
    simp
  pentagon := ω.pentagon
  counit_left := (ofBialgebra k H).counit_left
  counit_right := (ofBialgebra k H).counit_right
  normalized := ω.normalized

local notation "I" => toConv (AlgHom.id k H)
local notation "S" => toConv (antipodeAlgHom k H)

/-- The evaluation element, as a unit of the coordinate algebra. -/
def alpha : Hˣ := pointValues ω.val (S) (I) (S)

theorem cancellation : ω.alpha * pointValues ω.val (I) (S) (I) = 1 := by
  have h := point_pentagon H ω.quasi rfl
  have n := h.normalized_of_middle (point_unit ω.quasi rfl)
  have e := h (I) (S) (I) (S)
  rw [AlgHom.id_antipode_cancel,AlgHom.antipode_id_cancel,n.left,n.right,n.middle,
    one_mul,mul_one,mul_comm] at e
  exact e.symm

private theorem eval_contract (a : H) (t : T₂) :
    contract (antipode k) (LinearMap.mulLeft k a) t = eval₂ (S) (I) t * a := by
  induction t with
  | add _ _ p q => rw [map_add,map_add,p,q,add_mul]
  | tmul x y =>
    rw [contract_tmul,two]
    change antipode k x * (a*y) = (antipode k x * y) * a
    ac_rfl

private theorem direct (a : H) (t : T₃) :
    contractThree (LinearMap.mulRight k (1:H)) (antipode k) (LinearMap.mulLeft k a) t =
      a * eval₃ (I) (S) (I) t := by
  induction t with
  | add _ _ p q => rw [map_add,map_add,p,q,mul_add]
  | tmul x y =>
    induction y with
    | add _ _ p q => rw [tmul_add,map_add,map_add,p,q,mul_add]
    | tmul y z =>
      rw [contractThree_tmul,three,two]
      change x*1 * (antipode k y * (a*z)) = a * (x * (antipode k y * z))
      rw [mul_one]
      ac_rfl

private theorem reverse (a : H) (t : T₃) :
    contractThree ((LinearMap.mulRight k a).comp (antipode k)) (LinearMap.mulRight k (1:H))
      (antipode k) t = a * eval₃ (S) (I) (S) t := by
  induction t with
  | add _ _ p q => rw [map_add,map_add,p,q,mul_add]
  | tmul x y =>
    induction y with
    | add _ _ p q => rw [tmul_add,map_add,map_add,p,q,mul_add]
    | tmul y z =>
      rw [contractThree_tmul,three,two]
      change antipode k x * a * (y*1 * antipode k z) = a * (antipode k x * (y * antipode k z))
      rw [mul_one]
      ac_rfl

/-- The quasi-antipode uses inversion of the group scheme, the scalar
ω(g⁻¹,g,g⁻¹) for evaluation, and one for coevaluation. -/
def quasiAntipode : QuasiAntipode ω.quasi where
  «S» := antipodeAlgHomOp k H
  α := ω.alpha.val
  β := 1
  eval_identity x := by
    change contract (antipode k) (LinearMap.mulLeft k ω.alpha.val) ((Δ) x) = (ε) x • ω.alpha.val
    rw [eval_contract,eval_comul,AlgHom.antipode_id_cancel,AlgHom.convOne_apply,Algebra.smul_def]
  coeval_identity x := (QuasiAntipode.ofHopfAlgebra k H).coeval_identity x
  triangle := by
    change contractThree _ (antipode k) _ ω.val.val = _
    rw [direct]
    exact congrArg Units.val ω.cancellation
  triangle_inv := by
    change contractThree ((LinearMap.mulRight k ω.alpha.val).comp (antipode k))
      (LinearMap.mulRight k (1:H)) (antipode k) (ω.val⁻¹).val = 1
    rw [reverse]
    exact congrArg Units.val (mul_inv_cancel ω.alpha)

theorem bijective [FiniteDimensional k H] : Function.Bijective ω.quasiAntipode.S :=
  QuasiAntipode.ofHopfAlgebra_bijective k H (finite_antipode_bijective k H)

end CoordinateCocycle
end CatLib
