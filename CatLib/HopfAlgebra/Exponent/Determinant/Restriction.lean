/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:11:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Determinant.Tensor

/-! # Determinants under restriction to free summands -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Det
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {V W Z : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z]
variable {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (π : A →ₐ[k] End k V) (σ : B →ₐ[k] End k W)

theorem pair_map {R S : Type*} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    (i : R →ₐ[k] A) (j : S →ₐ[k] B) (z : R ⊗[k] S) :
    pair π σ (Algebra.TensorProduct.map i j z) = pair (π.comp i) (σ.comp j) z := by
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul x y => simp

variable [FiniteDimensional k V] [FiniteDimensional k W] [FiniteDimensional k Z]

/-- A multiplicity space on the first factor raises the determinant to
the dimension of that space. -/
theorem repeated {L : Type*} [AddCommGroup L] [Module k L]
    (τ : A →ₐ[k] End k L) (e : V ⊗[k] Z ≃ₗ[k] L)
    (h : ∀ a x z, e (π a x ⊗ₜ[k] z) = τ a (e (x ⊗ₜ[k] z))) (t : A ⊗[k] B) :
    LinearMap.det (pair τ σ t) = LinearMap.det (pair π σ t) ^ finrank k Z := by
  let u := (TensorProduct.rightComm k V W Z).trans
    (TensorProduct.congr e (LinearEquiv.refl k W))
  apply copies u
  intro v z
  induction t with
  | add t w ht hw =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ht, hw]
  | tmul a b =>
    induction v with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul x y => simp [u, h]

theorem repeated_right {L : Type*} [AddCommGroup L] [Module k L]
    (τ : B →ₐ[k] End k L) (e : W ⊗[k] Z ≃ₗ[k] L)
    (h : ∀ b y z, e (σ b y ⊗ₜ[k] z) = τ b (e (y ⊗ₜ[k] z))) (t : A ⊗[k] B) :
    LinearMap.det (pair π τ t) = LinearMap.det (pair π σ t) ^ finrank k Z := by
  rw [← flip π τ, ← flip π σ, repeated σ π τ e h]

end CatLib.HopfExponent.Det
