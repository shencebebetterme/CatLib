/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:22:03 +08:00
-/
module

public import CatLib.HopfAlgebra.CoactionShear
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.YetterDrinfeld.LeftComoduleBasic
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Relative Hopf modules

For B ⊆ H and a left (H,B)-Hopf module M, the diagonal B-action on
H ⊗ M is conjugate to the action on the second factor alone.
On B ⊗ M it is also conjugate to the action on the first factor alone.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHopfModule
open Coalgebra HopfAlgebra TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k B H M : Type*} [Field k] [Ring B] [Ring H] [HopfAlgebra k B] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
  (f : B →ₐc[k] H) (δ : LeftCoaction k H M)

def action : B ⊗[k] B →ₐ[k] Module.End k (H ⊗[k] M) :=
  Module.endTensorEndAlgHom.comp
    (Algebra.TensorProduct.map ((Algebra.lmul k H).comp f.toAlgHom)
      (Algebra.lsmul (A := B) k k M))

theorem action_tmul (b c : B) (x : H) (y : M) :
    action f (b ⊗ₜ[k] c) (x ⊗ₜ[k] y) = (f b * x) ⊗ₜ[k] (c • y) := rfl

/-- The coaction is B-linear for the diagonal action through the inclusion. -/
def Compatible : Prop :=
  ∀ (b : B) (x : M), δ.coact (b • x) = action f (comul (R := k) b) (δ.coact x)

variable [FiniteDimensional k H]

def shift : H ⊗[k] M ≃ₗ[k] H ⊗[k] M := by
  let := Coopposite.hopfAlgebra (finite_antipode_bijective k H)
  exact ((TensorProduct.comm k H M).trans
    (δ.toCoopposite.shear (Algebra.lmul k (Coopposite H)))).trans
      (TensorProduct.comm k M H)

theorem shift_tmul (x : H) (y : M) :
    shift δ (x ⊗ₜ[k] y) = (LinearMap.mulRight k x).rTensor M (δ.coact y) := by
  let := Coopposite.hopfAlgebra (finite_antipode_bijective k H)
  rw [shift, LinearEquiv.trans_apply, LinearEquiv.trans_apply, comm_tmul,
    RightCoaction.shear_tmul]
  unfold LeftCoaction.toCoopposite
  simp only [LinearMap.comp_apply]
  generalize δ.coact y = t
  induction t with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul => rfl

theorem shift_action (h : Compatible f δ) (b : B) (x : H) (y : M) :
    shift δ (x ⊗ₜ[k] (b • y)) = action f (comul (R := k) b) (shift δ (x ⊗ₜ[k] y)) := by
  rw [shift_tmul, shift_tmul, h]
  generalize comul (R := k) b = t
  generalize δ.coact y = u
  induction u with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul a z =>
    induction t with
    | add s t hs ht => simp only [map_add,LinearMap.add_apply,hs,ht]
    | tmul c d => rw [action_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        action_tmul, LinearMap.mulRight_apply, LinearMap.mulRight_apply, mul_assoc]


/-- The regular shear takes multiplication on B to the diagonal action. -/
def regularShift (k B M : Type*) [Field k] [Ring B] [HopfAlgebra k B]
    [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] :
    B ⊗[k] M ≃ₗ[k] B ⊗[k] M :=
  (RightCoaction.regular k B).shear (Algebra.lsmul (A := B) k k M)

theorem regularShift_tmul (a : B) (y : M) :
    regularShift k B M (a ⊗ₜ[k] y) =
      action (BialgHom.id k B) (comul (R := k) a) ((1 : B) ⊗ₜ[k] y) := by
  rw [regularShift, RightCoaction.shear_tmul]
  change (LinearMap.applyₗ (R := k) y ∘ₗ
    (Algebra.lsmul (A := B) k k M).toLinearMap).lTensor B (comul (R := k) a) = _
  generalize comul (R := k) a = t
  induction t with
  | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]
  | tmul c d =>
    rw [action_tmul, LinearMap.lTensor_tmul, mul_one]
    rfl

theorem regularShift_action (b a : B) (y : M) :
    regularShift k B M ((b * a) ⊗ₜ[k] y) =
      action (BialgHom.id k B) (comul (R := k) b) (regularShift k B M (a ⊗ₜ[k] y)) := by
  rw [regularShift_tmul, regularShift_tmul, Bialgebra.comul_mul, map_mul]
  rfl

end CatLib.RelativeHopfModule
