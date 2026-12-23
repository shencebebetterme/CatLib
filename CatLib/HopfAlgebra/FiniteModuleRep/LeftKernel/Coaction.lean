/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:42:56 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Augmentation

/-! # The restricted coproduct on a left coideal subalgebra -/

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

local notation "j" => Algebra.TensorProduct.map (AlgHom.id k H) K.val

omit [FiniteDimensional k H] in
theorem tensor_inj {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] {f : V →ₗ[k] W} (h : Function.Injective f) :
    Function.Injective (TensorProduct.map (LinearMap.id : H →ₗ[k] H) f) :=
  TensorProduct.map_injective_of_flat_flat _ _ (fun _ _ e => e) h

include c in
theorem coact_exists (a : K) : ∃ t : H ⊗[k] K, (j) t = comul (R := k) a.val := by
  let r := adapted (k := k) a.val
  let v (i : Fin (Module.finrank k H)) : K := ⟨r.right i,adapted_mem c a.property i⟩
  refine ⟨∑ i ∈ r.index, r.left i ⊗ₜ[k] v i,?_⟩
  rw [map_sum]
  exact r.eq

def coaction : K →ₐ[k] H ⊗[k] K := by
  have inj : Function.Injective (j) := tensor_inj (f := (ι₀)) Subtype.val_injective
  let d := (Bialgebra.comulAlgHom k H).comp K.val
  let t (a : K) := (coact_exists c a).choose
  have e (a : K) : (j) (t a) = d a := (coact_exists c a).choose_spec
  exact {
    toFun := t
    map_zero' := inj (by rw [e,map_zero,map_zero])
    map_one' := inj (by rw [e,map_one,map_one])
    map_add' x y := inj (by rw [e,map_add,map_add,e,e])
    map_mul' x y := inj (by rw [e,map_mul,map_mul,e,e])
    commutes' x := inj (by rw [e,AlgHom.commutes,AlgHom.commutes]) }

local notation "δ₀" => coaction c

theorem include_coaction (a : K) :
    TensorProduct.map LinearMap.id (ι₀) ((δ₀) a) = comul (R := k) a.val :=
  (coact_exists c a).choose_spec

theorem coaction_counit (a : K) : (counit (R := k)).rTensor K ((δ₀) a) = 1 ⊗ₜ[k] a := by
  apply TensorProduct.map_injective_of_flat_flat (LinearMap.id : k →ₗ[k] k)
    (ι₀) (fun _ _ e => e) Subtype.val_injective
  rw [LinearMap.rTensor,TensorProduct.map_map,TensorProduct.map_tmul]
  have w := rTensor_counit_comul (R := k) a.val
  rw [← include_coaction c a,LinearMap.rTensor,TensorProduct.map_map] at w
  exact w

theorem coaction_coassoc (a : K) :
    TensorProduct.assoc k H H K ((comul (R := k) (A := H)).rTensor K ((δ₀) a)) =
      (δ₀).toLinearMap.lTensor H ((δ₀) a) := by
  apply tensor_inj (tensor_inj (f := (ι₀)) Subtype.val_injective)
  have t := coassoc_apply (R := k) a.val
  rw [← include_coaction c a] at t
  have w (z : H ⊗[k] K) :
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (ι₀))
        ((δ₀).toLinearMap.lTensor H z) =
        (comul (R := k) (A := H)).lTensor H (TensorProduct.map LinearMap.id (ι₀) z) := by
    induction z with
    | tmul x y =>
      exact congrArg (x ⊗ₜ[k] ·) (include_coaction c y)
    | add x y hx hy => simp only [map_add,hx,hy]
  rw [w,← t]
  generalize (δ₀) a = z
  induction z with
  | tmul x y =>
    rw [LinearMap.rTensor_tmul,TensorProduct.map_tmul,LinearMap.rTensor_tmul,LinearMap.id_apply]
    generalize comul (R := k) x = d
    induction d with
    | tmul r s => rfl
    | add r s hr hs => simp only [TensorProduct.add_tmul,map_add,hr,hs]
  | add x y hx hy => simp only [map_add,hx,hy]

end CatLib.LeftCoideal
