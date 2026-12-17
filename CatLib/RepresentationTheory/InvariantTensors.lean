/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:18:22 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtDuality
public import Mathlib.RepresentationTheory.Invariants

/-! # Invariant tensors with a self-dual factor

An invariant of `V ⊗ W` is an intertwiner from `V` to `W` once a
self-duality of `V` is chosen. The correspondence is natural in `W`.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvariantTensors
open Representation
open scoped TensorProduct
variable {k G V W Z : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
  {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G Z}

/-- The map on invariant subspaces induced by an intertwiner. -/
def map (f : σ.IntertwiningMap τ) : σ.invariants →ₗ[k] τ.invariants where
  toFun w := ⟨f w.val, fun g => by rw [← IntertwiningMap.isIntertwining σ τ f g w.val, w.property g]⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)

/-- Equivalent representations have isomorphic invariant subspaces. -/
def congr (e : σ.Equiv τ) : σ.invariants ≃ₗ[k] τ.invariants where
  __ := map e.toIntertwiningMap
  invFun := map e.symm.toIntertwiningMap
  left_inv w := Subtype.ext (e.toLinearEquiv.symm_apply_apply w.val)
  right_inv z := Subtype.ext (e.toLinearEquiv.apply_symm_apply z.val)

variable (d : ρ.Equiv ρ.dual) (σ)

/-- Apply a self-duality in the first slot. -/
def dualize : (ρ.tprod σ).Equiv (ρ.dual.tprod σ) where
  toLinearEquiv := TensorProduct.congr d.toLinearEquiv (LinearEquiv.refl k W)
  isIntertwining' g := by
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      Representation.Equiv.toLinearEquiv_apply, IntertwiningMap.isIntertwining ρ ρ.dual d.toIntertwiningMap]

variable [FiniteDimensional k V]

/-- Invariant tensors are equivariant linear maps. -/
def equiv : (ρ.tprod σ).invariants ≃ₗ[k] ρ.IntertwiningMap σ :=
  congr ((dualize σ d).trans (Representation.Equiv.dualTensorHom ρ σ)) ≪≫ₗ
    Representation.invariantsEquivIntertwiningMap ρ σ

/-- Evaluation of the corresponding linear map on a vector. -/
def contract (v : V) : V ⊗[k] W →ₗ[k] W :=
  (LinearMap.applyₗ v).comp
    ((dualize σ d).trans (Representation.Equiv.dualTensorHom ρ σ)).toLinearMap

theorem equiv_apply (t : (ρ.tprod σ).invariants) (v : V) :
    equiv σ d t v = contract σ d v t.val := rfl

@[simp] theorem contract_tmul (v u : V) (w : W) :
    contract σ d v (u ⊗ₜ w) = d.toLinearEquiv u v • w := by
  change dualTensorHomEquiv (R := k) (M := V) (N := W)
    (TensorProduct.congr d.toLinearEquiv (LinearEquiv.refl k W) (u ⊗ₜ w)) v = _
  simp

variable {σ}

theorem natural (f : σ.IntertwiningMap τ) (t : (ρ.tprod σ).invariants) (v : V) :
    equiv τ d (map (f.lTensor ρ) t) v = f (equiv σ d t v) := by
  have h (z : V ⊗[k] W) : contract τ d v (f.lTensor ρ z) = f (contract σ d v z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx,hy]
    | tmul x y => simp [IntertwiningMap.lTensor_apply]
  exact h t.val

end CatLib.InvariantTensors
