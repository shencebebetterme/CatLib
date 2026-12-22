/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:00:20 +08:00
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Cancellation along the group law on a pair of coordinates -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open Coalgebra HopfAlgebra
open scoped TensorProduct
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

def shear (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k H).rTensor H ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    (comul (R := k)).lTensor H

theorem shear_apply (x y : H) :
    shear k H (x ⊗ₜ[k] y) = (LinearMap.mul k H x).rTensor H (comul y) := by
  simp only [shear,LinearMap.comp_apply,LinearMap.lTensor_tmul]
  induction comul (R := k) y with
  | tmul a b => rfl
  | add a b ha hb => rw [TensorProduct.tmul_add,map_add,map_add,map_add,ha,hb]

theorem shear_antipode (b : H) :
    shear k H ((antipode k).rTensor H (comul b)) = 1 ⊗ₜ[k] b := by
  have w : shear k H ∘ₗ (antipode k).rTensor H =
      (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).rTensor H ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ (comul (R := k)).lTensor H := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,shear_apply,LinearMap.lTensor_tmul]
    induction comul (R := k) y with
    | tmul a b => rfl
    | add a b ha hb => rw [TensorProduct.tmul_add,map_add,map_add,map_add,ha,hb]
  have d := LinearMap.congr_fun (coassoc (R := k) (A := H)) b
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at d
  rw [← LinearMap.comp_apply,w,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,← d,LinearEquiv.symm_apply_apply,← LinearMap.rTensor_comp_apply,
    LinearMap.comp_assoc,mul_antipode_rTensor_comul,LinearMap.rTensor_comp_apply,rTensor_counit_comul]
  simp

theorem shear_surjective : Function.Surjective (shear k H) := by
  intro z
  induction z with
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add _ _ _⟩
  | tmul x y =>
    have e (z : H ⊗[k] H) : shear k H ((LinearMap.mul k H x).rTensor H z) =
        (LinearMap.mul k H x).rTensor H (shear k H z) := by
      induction z with
      | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
      | tmul a b =>
        rw [LinearMap.rTensor_tmul,shear_apply,shear_apply]
        induction comul (R := k) b with
        | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
        | tmul a b => simp [mul_assoc]
    exact ⟨_,(e ((antipode k).rTensor H (comul y))).trans (by
      rw [shear_antipode,LinearMap.rTensor_tmul,LinearMap.mul_apply',mul_one])⟩

theorem shear_ext {E : Type*} [AddCommGroup E] [Module k E]
    (p q : H →ₗ[k] H →ₗ[k] E)
    (w : ∀ x y, ∃ (n : ℕ) (u v : Fin n → H),
      comul (R := k) y = ∑ j, u j ⊗ₜ[k] v j ∧
      ∑ j, p (x * u j) (v j) = ∑ j, q (x * u j) (v j)) : p = q := by
  have e : TensorProduct.lift p ∘ₗ shear k H = TensorProduct.lift q ∘ₗ shear k H := by
    apply TensorProduct.ext'
    intro x y
    obtain ⟨n,u,v,h,r⟩ := w x y
    simp only [LinearMap.comp_apply,shear_apply,h,map_sum,LinearMap.rTensor_tmul,
      TensorProduct.lift.tmul,LinearMap.mul_apply']
    exact r
  have t : TensorProduct.lift p = TensorProduct.lift q := LinearMap.ext fun x => by
    obtain ⟨y,rfl⟩ := shear_surjective (k := k) (H := H) x
    exact LinearMap.congr_fun e y
  exact LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.congr_fun t (x ⊗ₜ[k] y)

end CatLib.SchemeAction