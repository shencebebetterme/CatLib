/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:52:08 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Monoidal
public import CatLib.HopfAlgebra.Quantum.TwistLegs

/-! # How tensor legs act on modules of arbitrary dimension -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v
section Algebra
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
/-- The invertible action of the gauge tensor. -/
def tensorActionEquiv (J : (B ⊗[k] B)ˣ) (X Y : ModuleRep k B) :
    (X.V ⊗[k] Y.V) ≃ₗ[k] (X.V ⊗[k] Y.V) :=
  LinearEquiv.ofLinearMap (X.tensorAction Y J.val) (X.tensorAction Y J.inv)
    (show X.tensorAction Y J.val * X.tensorAction Y J.inv = 1 by
      rw [← map_mul, Units.val_inv, map_one])
    (show X.tensorAction Y J.inv * X.tensorAction Y J.val = 1 by
      rw [← map_mul, Units.inv_val, map_one])

section Naturality
variable {X Y X' Y' : ModuleRep k B}

/-- Intertwiners commute with an arbitrary two-tensor acting on the factors. -/
theorem tensorAction_naturality (J : B ⊗[k] B) (f : X ⟶ X') (g : Y ⟶ Y') :
    X'.tensorAction Y' J ∘ₗ TensorProduct.map (linear f).hom (linear g).hom =
      TensorProduct.map (linear f).hom (linear g).hom ∘ₗ X.tensorAction Y J := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    tensorAction_apply_tmul, tensorAction_apply_tmul, TensorProduct.map_map, eval_map, eval_map]

end Naturality


end Algebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H]
variable (X Y Z : ModuleRep k H)
local notation "T₃" => H ⊗[k] (H ⊗[k] H)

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

variable (J : H ⊗[k] H)
local notation "act" => tripleAction X Y Z
local notation "α₀" => TensorProduct.assoc k X.V Y.V Z.V

theorem tensorAction_firstTwo (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    α₀ ((X.tensorAction Y J).rTensor Z.V t) = act (firstTwo J) (α₀ t) := by
  suffices h : (α₀).toLinearMap ∘ₗ (X.tensorAction Y J).rTensor Z.V =
      act (firstTwo J) ∘ₗ (α₀).toLinearMap from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun x y z => ?_
  change α₀ (X.tensorAction Y J (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
    act (firstTwo J) (x ⊗ₜ[k] (y ⊗ₜ[k] z))
  rw [tensorAction_apply_tmul, tripleAction_apply]
  induction J using TensorProduct.inductionOn with
  | tmul a b => simp [firstTwo]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

theorem tensorAction_deltaFirst (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    α₀ ((tensor X Y).tensorAction Z J t) = act (TensorLeg.deltaFirst (Bialgebra.comulAlgHom k H) J) (α₀ t) := by
  suffices h : (α₀).toLinearMap ∘ₗ (tensor X Y).tensorAction Z J =
      act (TensorLeg.deltaFirst (Bialgebra.comulAlgHom k H) J) ∘ₗ (α₀).toLinearMap from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun x y z => ?_
  have h := (tensor X Y).tensorAction_apply_tmul Z J (x ⊗ₜ[k] y) z
  rw [eval_tensor, ← LinearMap.map_rTensor] at h
  refine (congrArg (α₀) h).trans ?_
  exact (TensorProduct.map_map_assoc (X.eval x) (Y.eval y) (Z.eval z) _).symm.trans
    (tripleAction_apply X Y Z _ x y z).symm

theorem tensorAction_lastTwo (t : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    (Y.tensorAction Z J).lTensor X.V t = act (lastTwo J) t := by
  induction t using TensorProduct.inductionOn with
  | tmul x a =>
    change x ⊗ₜ[k] Y.tensorAction Z J a = X.ρ 1 x ⊗ₜ[k] Y.tensorAction Z J a
    rw [map_one]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem tensorAction_deltaLast (t : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    X.tensorAction (tensor Y Z) J t = act (deltaLast (Bialgebra.comulAlgHom k H) J) t := by
  suffices h : X.tensorAction (tensor Y Z) J =
      act (deltaLast (Bialgebra.comulAlgHom k H) J) from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have h := X.tensorAction_apply_tmul (tensor Y Z) J x (y ⊗ₜ[k] z)
  rw [eval_tensor, ← LinearMap.map_lTensor] at h
  exact h.trans (tripleAction_apply X Y Z _ x y z).symm

end CatLib.ModuleRep
