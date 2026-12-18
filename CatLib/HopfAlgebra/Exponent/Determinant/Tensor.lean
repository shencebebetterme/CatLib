/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:09:36 +08:00
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Determinants of tensor actions and changes of model -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Det
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {V W Z : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z]

theorem tensor [FiniteDimensional k V] [FiniteDimensional k W] (f : End k V) (g : End k W) :
    LinearMap.det (TensorProduct.map f g) =
      LinearMap.det f ^ finrank k W * LinearMap.det g ^ finrank k V := by
  let b := finBasis k V
  let c := finBasis k W
  rw [← LinearMap.det_toMatrix (b.tensorProduct c), TensorProduct.toMatrix_map,
    Matrix.det_kronecker, LinearMap.det_toMatrix, LinearMap.det_toMatrix, Fintype.card_fin,
    Fintype.card_fin]

theorem intertwine (e : V ≃ₗ[k] W) (f : End k V) (g : End k W)
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.det f = LinearMap.det g := by
  rw [← LinearMap.det_conj f e]
  congr 1
  exact LinearMap.ext fun x => (h (e.symm x)).trans (congrArg g (e.apply_symm_apply x))

theorem copies [FiniteDimensional k V] [FiniteDimensional k W]
    (e : V ⊗[k] W ≃ₗ[k] Z) (f : End k V) (g : End k Z)
    (h : ∀ x y, e (f x ⊗ₜ[k] y) = g (e (x ⊗ₜ[k] y))) :
    LinearMap.det g = LinearMap.det f ^ finrank k W := by
  have d := intertwine e (TensorProduct.map f (LinearMap.id (M := W))) g (by
    intro z
    induction z with
    | tmul x y => rw [TensorProduct.map_tmul, LinearMap.id_apply, h]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add])
  rw [← d, tensor, LinearMap.det_id, one_pow, mul_one]

variable {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (π : A →ₐ[k] End k V) (σ : B →ₐ[k] End k W)

/-- Exterior tensor product of two algebra actions. -/
def pair : A ⊗[k] B →ₐ[k] End k (V ⊗[k] W) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map π σ)

@[simp] theorem pair_tmul (a : A) (b : B) :
    pair π σ (a ⊗ₜ[k] b) = TensorProduct.map (π a) (σ b) :=
  TensorProduct.ext' fun _ _ => rfl

theorem flip (z : A ⊗[k] B) :
    LinearMap.det (pair σ π (Algebra.TensorProduct.comm k A B z)) =
      LinearMap.det (pair π σ z) := by
  symm
  apply intertwine (TensorProduct.comm k V W)
  intro t
  induction z with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp

theorem change_first (τ : A →ₐ[k] End k Z) (e : V ≃ₗ[k] Z)
    (h : ∀ a x, e (π a x) = τ a (e x)) (z : A ⊗[k] B) :
    LinearMap.det (pair π σ z) = LinearMap.det (pair τ σ z) := by
  apply intertwine (TensorProduct.congr e (LinearEquiv.refl k W))
  intro t
  induction z with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [h]

end CatLib.HopfExponent.Det
