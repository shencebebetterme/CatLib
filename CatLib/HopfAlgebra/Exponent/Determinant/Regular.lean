/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:10:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Determinant.Tensor
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # The diagonal action on the regular module tensored with a representation -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Det
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

open Coalgebra HopfAlgebra
variable {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)

def diagonal : H →ₐ[k] End k (H ⊗[k] V) :=
  (pair (Algebra.lmul k H) π).comp (Bialgebra.comulAlgHom k H)

/-- Extend v ↦ 1 ⊗ v by the diagonal action. -/
def shear : End k (H ⊗[k] V) :=
  TensorProduct.lift ((LinearMap.llcomp k V (H ⊗[k] V) (H ⊗[k] V) |>.flip
    (TensorProduct.mk k H V 1)) ∘ₗ (diagonal π).toLinearMap)

theorem shear_tmul (x : H) (v : V) :
    shear π (x ⊗ₜ[k] v) = diagonal π x (1 ⊗ₜ[k] v) := rfl

theorem shear_sum {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) (v : V) :
    shear π (x ⊗ₜ[k] v) = ∑ i ∈ r.index, r.left i ⊗ₜ[k] π (r.right i) v := by
  rw [shear_tmul, diagonal, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← r.eq, map_sum,
    LinearMap.sum_apply]
  simp

theorem shear_surjective : Function.Surjective (shear π) := by
  intro z
  induction z with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩
  | tmul x v =>
    let r := ℛ k x
    let s := fun i => ℛ k (r.left i)
    let t := fun i => ℛ k (r.right i)
    let m := LinearMap.mul' k H ∘ₗ (antipode k (A := H)).lTensor H
    let u := LinearMap.applyₗ (R := k) v ∘ₗ π.toLinearMap
    refine ⟨∑ i ∈ r.index, r.left i ⊗ₜ[k] π (antipode k (r.right i)) v, ?_⟩
    have e := congrArg (TensorProduct.map (LinearMap.id (M := H)) (u ∘ₗ m))
      (sum_tmul_tmul_eq r s t)
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply] at e
    rw [map_sum]
    refine Eq.trans ?_ (e.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [shear_sum π (s i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = _ ⊗ₜ[k] π ((s i).right j * antipode k (r.right i)) v
      rw [map_mul, Module.End.mul_apply]
    · have h := congrArg (TensorProduct.map (LinearMap.id (M := H))
        (u ∘ₗ Algebra.linearMap k H)) (sum_tmul_counit_eq r)
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply] at h
      refine Eq.trans ?_ (h.trans ?_)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.tmul_sum]
        change _ ⊗ₜ[k] (∑ j ∈ (t i).index, u ((t i).left j * antipode k ((t i).right j))) = _
        rw [← map_sum, sum_mul_antipode_eq_algebraMap_counit (t i)]
        rfl
      · change x ⊗ₜ[k] π (algebraMap k H 1) v = _
        rw [map_one, map_one, Module.End.one_apply]

variable [FiniteDimensional k H] [FiniteDimensional k V]

def shearEquiv : H ⊗[k] V ≃ₗ[k] H ⊗[k] V :=
  LinearEquiv.ofBijective _ ⟨LinearMap.injective_iff_surjective.mpr (shear_surjective π),
    shear_surjective π⟩

theorem shear_intertwines (x : H) (t : H ⊗[k] V) :
    shearEquiv π (TensorProduct.map (Algebra.lmul k H x) LinearMap.id t) =
      diagonal π x (shearEquiv π t) := by
  induction t with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a v =>
    change shear π ((x*a) ⊗ₜ[k] v) = diagonal π x (shear π (a ⊗ₜ[k] v))
    rw [shear_tmul, shear_tmul, map_mul, Module.End.mul_apply]

theorem det_diagonal (x : H) :
    LinearMap.det (diagonal π x) = LinearMap.det (Algebra.lmul k H x) ^ finrank k V :=
  copies (shearEquiv π) _ _ fun a v => (shear_intertwines π x (a ⊗ₜ[k] v))

end CatLib.HopfExponent.Det
