/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:34:02 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Tensor

/-! # The associator on quasi-bialgebra modules (EGNO (5.25))

Acting by the three-tensor Φ after reassociation intertwines the two
actions of the algebra exactly by quasi-coassociativity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra

open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H)

set_option backward.isDefEq.respectTransparency false

local notation "T₃" => H ⊗[k] (H ⊗[k] H)

variable (X Y Z : FiniteModuleRep k H)

/-- Independent actions on the three factors of a right-associated tensor product. -/
def tripleAction : T₃ →ₐ[k] Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map X.ρ (Y.tensorAction Z))

theorem tripleAction_apply (p : T₃) (x : X.V) (y : Y.V) (z : Z.V) :
    tripleAction X Y Z p (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z)) p := by
  suffices h : (LinearMap.applyₗ (R := k) (x ⊗ₜ[k] (y ⊗ₜ[k] z))) ∘ₗ
      (tripleAction X Y Z).toLinearMap =
        TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z)) from
    LinearMap.congr_fun h p
  exact TensorProduct.ext_threefold' fun _ _ _ => rfl

/-- The action of Φ on the right-associated product is invertible. -/
def phiEquiv : (X.V ⊗[k] (Y.V ⊗[k] Z.V)) ≃ₗ[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V)) :=
  LinearEquiv.ofLinearMap (tripleAction X Y Z Q.associator.val)
    (tripleAction X Y Z Q.associator.inv)
    (show tripleAction X Y Z Q.associator.val * tripleAction X Y Z Q.associator.inv = 1 by
      rw [← map_mul, Units.val_inv, map_one])
    (show tripleAction X Y Z Q.associator.inv * tripleAction X Y Z Q.associator.val = 1 by
      rw [← map_mul, Units.inv_val, map_one])

/-- The vector space isomorphism underlying EGNO (5.25). -/
def associatorEquiv : (X.V ⊗[k] Y.V ⊗[k] Z.V) ≃ₗ[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V)) :=
  (TensorProduct.assoc k X.V Y.V Z.V).trans (Q.phiEquiv X Y Z)

theorem associatorEquiv_apply (x : X.V) (y : Y.V) (z : Z.V) :
    Q.associatorEquiv X Y Z (x ⊗ₜ[k] y ⊗ₜ[k] z) =
      TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z)) Q.associator.val :=
  tripleAction_apply X Y Z _ x y z

private theorem left_action (a : H) (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    TensorProduct.assoc k X.V Y.V Z.V ((Q.tensor (Q.tensor X Y) Z).ρ a t) =
      tripleAction X Y Z (TensorProduct.assoc k H H H (Q.delta.toLinearMap.rTensor H (Q.delta a)))
        (TensorProduct.assoc k X.V Y.V Z.V t) := by
  let α := (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap
  suffices h : α ∘ₗ (Q.tensor (Q.tensor X Y) Z).ρ a =
      tripleAction X Y Z (TensorProduct.assoc k H H H (Q.delta.toLinearMap.rTensor H (Q.delta a)))
        ∘ₗ α from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun x y z => ?_
  have h := Q.tensor_ρ_apply_tmul (Q.tensor X Y) Z a (x ⊗ₜ[k] y) z
  rw [eval_tensor, ← LinearMap.map_rTensor] at h
  refine (congrArg (TensorProduct.assoc k X.V Y.V Z.V) h).trans ?_
  exact (TensorProduct.map_map_assoc (X.eval x) (Y.eval y) (Z.eval z) _).symm.trans
    (tripleAction_apply X Y Z _ x y z).symm

private theorem right_action (a : H) (t : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    (Q.tensor X (Q.tensor Y Z)).ρ a t =
      tripleAction X Y Z (Q.delta.toLinearMap.lTensor H (Q.delta a)) t := by
  suffices h : (Q.tensor X (Q.tensor Y Z)).ρ a =
      tripleAction X Y Z (Q.delta.toLinearMap.lTensor H (Q.delta a)) from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have h := Q.tensor_ρ_apply_tmul X (Q.tensor Y Z) a x (y ⊗ₜ[k] z)
  rw [eval_tensor, ← LinearMap.map_lTensor] at h
  exact h.trans (tripleAction_apply X Y Z _ x y z).symm

/-- Quasi-coassociativity is precisely the intertwining condition for (5.25). -/
theorem associator_comm (a : H) (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    Q.associatorEquiv X Y Z ((Q.tensor (Q.tensor X Y) Z).ρ a t) =
      (Q.tensor X (Q.tensor Y Z)).ρ a (Q.associatorEquiv X Y Z t) := by
  change tripleAction X Y Z Q.associator.val (TensorProduct.assoc k X.V Y.V Z.V _) = _
  rw [left_action, right_action, Q.quasi_coassoc, map_mul, map_mul]
  change _ = ((tripleAction X Y Z Q.associator.val * _) *
    tripleAction X Y Z Q.associator.inv * tripleAction X Y Z Q.associator.val)
      (TensorProduct.assoc k X.V Y.V Z.V t)
  rw [mul_assoc, ← map_mul _ Q.associator.inv, Units.inv_val, map_one, mul_one]
  rfl

/-- The associativity constraint of the representation category. -/
def associatorIso : Q.tensor (Q.tensor X Y) Z ≅ Q.tensor X (Q.tensor Y Z) :=
  FiniteModuleRep.isoMk (Q.associatorEquiv X Y Z).toModuleIso (Q.associator_comm X Y Z)

theorem associatorIso_hom_apply (x : X.V) (y : Y.V) (z : Z.V) :
    (Q.associatorIso X Y Z).hom.hom.hom (x ⊗ₜ[k] y ⊗ₜ[k] z) =
      TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z)) Q.associator.val :=
  Q.associatorEquiv_apply X Y Z x y z

end CatLib.QuasiBialgebra
