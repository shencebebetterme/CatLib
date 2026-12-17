/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:52:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import CatLib.HopfAlgebra.QuasiRep.Associator

/-! # How a two-tensor acts on units and triple tensor products

These identities simultaneously describe gauge transformations on
quasi-bialgebra modules and the tensor constraints of a twisted forgetful
functor. No cocycle or invertibility hypothesis is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory MonoidalCategory FiniteModuleRep TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
    (R : QuasiBialgebra k B)

/-- The invertible action of the gauge tensor. -/
def tensorActionEquiv (J : (B ⊗[k] B)ˣ) (X Y : FiniteModuleRep k B) :
    (X.V ⊗[k] Y.V) ≃ₗ[k] (X.V ⊗[k] Y.V) :=
  LinearEquiv.ofLinearMap (X.tensorAction Y J.val) (X.tensorAction Y J.inv)
    (show X.tensorAction Y J.val * X.tensorAction Y J.inv = 1 by
      rw [← map_mul, Units.val_inv, map_one])
    (show X.tensorAction Y J.inv * X.tensorAction Y J.val = 1 by
      rw [← map_mul, Units.inv_val, map_one])

section Naturality
variable {X Y X' Y' : FiniteModuleRep k B}

/-- Intertwiners commute with an arbitrary two-tensor acting on the factors. -/
theorem tensorAction_naturality (J : B ⊗[k] B) (f : X ⟶ X') (g : Y ⟶ Y') :
    X'.tensorAction Y' J ∘ₗ TensorProduct.map f.hom.hom g.hom.hom =
      TensorProduct.map f.hom.hom g.hom.hom ∘ₗ X.tensorAction Y J := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    tensorAction_apply_tmul, tensorAction_apply_tmul, TensorProduct.map_map, eval_map, eval_map]

end Naturality

variable (X : FiniteModuleRep k B) (J : B ⊗[k] B)

/-- Normalization makes J act trivially with the unit on the left. -/
theorem tensorAction_unit_left
    (hj : TensorProduct.lid k B (R.counit.toLinearMap.rTensor B J) = 1) : R.unit.tensorAction X J = 1 := by
  refine TensorProduct.ext' fun (r : k) (x : X.V) => ?_
  have h : R.counit.toLinearMap.rTensor B J = (1 : k) ⊗ₜ[k] (1 : B) :=
    (TensorProduct.lid k B).injective <| hj.trans (one_smul k (1 : B)).symm
  rw [tensorAction_apply_tmul, eval_unit, ← LinearMap.map_rTensor, h, TensorProduct.map_tmul]
  simp
  exact congrArg (fun c : k => c ⊗ₜ[k] x) (one_mul r)

/-- Normalization makes J act trivially with the unit on the right. -/
theorem tensorAction_unit_right
    (hj : TensorProduct.rid k B (R.counit.toLinearMap.lTensor B J) = 1) : X.tensorAction R.unit J = 1 := by
  refine TensorProduct.ext' fun (x : X.V) (r : k) => ?_
  have h : R.counit.toLinearMap.lTensor B J = (1 : B) ⊗ₜ[k] (1 : k) :=
    (TensorProduct.rid k B).injective <| hj.trans (one_smul k (1 : B)).symm
  rw [tensorAction_apply_tmul, eval_unit, ← LinearMap.map_lTensor, h, TensorProduct.map_tmul]
  simp
  exact congrArg (fun c : k => x ⊗ₜ[k] c) (one_mul r)

variable (Y Z : FiniteModuleRep k B)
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
    α₀ ((R.tensor X Y).tensorAction Z J t) = act (TensorLeg.deltaFirst R.delta J) (α₀ t) := by
  suffices h : (α₀).toLinearMap ∘ₗ (R.tensor X Y).tensorAction Z J =
      act (TensorLeg.deltaFirst R.delta J) ∘ₗ (α₀).toLinearMap from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun x y z => ?_
  have h := (R.tensor X Y).tensorAction_apply_tmul Z J (x ⊗ₜ[k] y) z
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
    X.tensorAction (R.tensor Y Z) J t = act (deltaLast R.delta J) t := by
  suffices h : X.tensorAction (R.tensor Y Z) J =
      act (deltaLast R.delta J) from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have h := X.tensorAction_apply_tmul (R.tensor Y Z) J x (y ⊗ₜ[k] z)
  rw [eval_tensor, ← LinearMap.map_lTensor] at h
  exact h.trans (tripleAction_apply X Y Z _ x y z).symm

end CatLib.QuasiBialgebra
