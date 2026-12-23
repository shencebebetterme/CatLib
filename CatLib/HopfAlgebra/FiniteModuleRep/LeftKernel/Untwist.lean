/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:43:54 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Coaction

/-! # Untwisting the tensor product with a regular coideal module -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {K : Subalgebra k H} (c : Stable K.toSubmodule)
local notation "ι₀" => K.val.toLinearMap
local notation "δ₀" => coaction c

open FiniteModuleRep
local notation "s₀" => LinearEquiv.toLinearMap (HasBijectiveAntipode.inverse (finite_antipode_bijective k H))
variable (X : FiniteModuleRep k H)

def transform (s : H →ₗ[k] H) : Module.End k (X.V ⊗[k] K) :=
  (TensorProduct.lift ((X.ρ.toLinearMap ∘ₗ s).flip)).rTensor K ∘ₗ
    (TensorProduct.assoc k X.V H K).symm.toLinearMap ∘ₗ
      (δ₀).toLinearMap.lTensor X.V

theorem transform_apply (s : H →ₗ[k] H) (v : X.V) (x : K) :
    transform c X s (v ⊗ₜ[k] x) = TensorProduct.map (X.eval v ∘ₗ s) LinearMap.id ((δ₀) x) := by
  simp only [transform,LinearMap.comp_apply,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply]
  generalize (δ₀) x = z
  induction z with
  | tmul a b => rfl
  | add a b ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]

theorem transform_cancel (v : X.V) (x : K) :
    transform c X LinearMap.id (transform c X (s₀) (v ⊗ₜ[k] x)) = v ⊗ₜ[k] x := by
  let m := LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
    TensorProduct.map (s₀) LinearMap.id
  have e : m ∘ₗ comul (R := k) = Algebra.linearMap k H ∘ₗ counit := by
    ext1 a
    let r := ℛ k a
    have eq := congrArg (s₀) (sum_mul_antipode_eq_smul r)
    simp only [map_sum,map_smul,LinearEquiv.coe_coe,HasBijectiveAntipode.inverse_mul,
      HasBijectiveAntipode.inverse_antipode,HasBijectiveAntipode.inverse_one] at eq
    rw [LinearMap.comp_apply,← r.eq,map_sum]
    refine eq.trans ?_
    exact (Algebra.algebraMap_eq_smul_one _).symm
  let t := TensorProduct.map (X.eval v ∘ₗ m) (LinearMap.id : K →ₗ[k] K)
  have aux (z : H ⊗[k] K) :
      transform c X LinearMap.id (TensorProduct.map (X.eval v ∘ₗ (s₀)) LinearMap.id z) =
        t ((TensorProduct.assoc k H H K).symm ((δ₀).toLinearMap.lTensor H z)) := by
    induction z with
    | add r s hr hs => simp only [map_add,hr,hs]
    | tmul a b =>
      rw [TensorProduct.map_tmul,transform_apply,LinearMap.lTensor_tmul]
      change TensorProduct.map _ _ ((δ₀) b) = t ((TensorProduct.assoc k H H K).symm (a ⊗ₜ[k] (δ₀) b))
      generalize (δ₀) b = y
      induction y with
      | add r s hr hs => simp only [TensorProduct.tmul_add,map_add,hr,hs]
      | tmul d f =>
        change X.ρ d (X.ρ ((s₀) a) v) ⊗ₜ[k] f = X.ρ (d * (s₀) a) v ⊗ₜ[k] f
        rw [map_mul]
        rfl
  rw [transform_apply,aux,← coaction_coassoc,LinearEquiv.symm_apply_apply]
  have w (z : H ⊗[k] K) :
      t ((comul (R := k) (A := H)).rTensor K z) =
        (LinearMap.toSpanSingleton k X.V v).rTensor K ((counit (R := k)).rTensor K z) := by
    induction z with
    | add r s hr hs => simp only [map_add,hr,hs]
    | tmul a b =>
      simp only [t,LinearMap.rTensor_tmul,TensorProduct.map_tmul,LinearMap.comp_apply,
        LinearMap.id_apply,eval_apply,LinearMap.toSpanSingleton_apply]
      rw [show m (comul a) = algebraMap k H (counit (R := k) a) from DFunLike.congr_fun e a,
        AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
      rfl
  rw [w,coaction_counit,LinearMap.rTensor_tmul,LinearMap.toSpanSingleton_apply,one_smul]

theorem transform_right (z : X.V ⊗[k] K) :
    transform c X LinearMap.id (transform c X (s₀) z) = z := by
  induction z with
  | tmul v x => exact transform_cancel c X v x
  | add r s hr hs => simp only [map_add,hr,hs]

theorem transform_injective : Function.Injective (transform c X LinearMap.id) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := transform c X LinearMap.id) rfl).mpr
  exact fun z => ⟨_,transform_right c X z⟩

theorem transform_left (z : X.V ⊗[k] K) :
    transform c X (s₀) (transform c X LinearMap.id z) = z :=
  transform_injective c X (transform_right c X _)

def twist : (X.V ⊗[k] K) ≃ₗ[k] (X.V ⊗[k] K) :=
  LinearEquiv.ofLinearMap (transform c X LinearMap.id) (transform c X (s₀))
    (LinearMap.ext (transform_right c X)) (LinearMap.ext (transform_left c X))

end CatLib.LeftCoideal
