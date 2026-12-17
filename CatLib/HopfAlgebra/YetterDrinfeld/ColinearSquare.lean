/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:36:11 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Compatible
public import CatLib.HopfAlgebra.YetterDrinfeld.LeftComodule

/-! # Colinearity of the Yetter–Drinfeld crossing, in vector spaces

The two routes in the colinearity square expand to the two sides of
the antipode-free form of (7.48), evaluated on the first component of
the coaction. We keep the last tensor factor, so no bases are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld
open Coalgebra LeftCoaction
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k K : Type*) [Field k] [Ring K] [HopfAlgebra k K]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Unbundled diagonal coaction. -/
def diagonal (δ : LeftCoaction k K V) (τ : LeftCoaction k K W) :
    V ⊗[k] W →ₗ[k] K ⊗[k] (V ⊗[k] W) :=
  TensorProduct.lift LeftCoaction.combine ∘ₗ TensorProduct.map δ.coact τ.coact

@[simp] theorem diagonal_tmul (δ : LeftCoaction k K V) (τ : LeftCoaction k K W) (v : V) (w : W) :
    diagonal k K δ τ (v ⊗ₜ[k] w) = combine (δ.coact v) (τ.coact w) := rfl

variable (δ : LeftCoaction k K V) (τ : LeftCoaction k K W) (ρ : K →ₐ[k] Module.End k V)

/-- Acting by the first component of a left coaction. -/
def actFirst (z : V) : K ⊗[k] W →ₗ[k] V ⊗[k] W :=
  ((LinearMap.applyₗ (R := k) z).comp ρ.toLinearMap).rTensor W

@[simp] theorem actFirst_tmul (z : V) (h : K) (x : W) :
    actFirst k K ρ z (h ⊗ₜ[k] x) = ρ h z ⊗ₜ[k] x := rfl

private theorem lhs_step (z : V) (a : K) (s : K ⊗[k] W) :
    (TensorProduct.assoc k K V W).symm (combine (δ.coact (ρ a z)) s) =
      (lhsTensor k K δ.coact ρ z).rTensor W
        ((TensorProduct.assoc k K K W).symm (a ⊗ₜ[k] s)) := by
  induction s with
  | tmul b x =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, lhsTensor_tmul]
    generalize δ.coact (ρ a z) = t
    induction t with
    | tmul c v => rfl
    | add t u ht hu => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ht, hu]
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]

private theorem lhs_expand (z : V) (s : K ⊗[k] W) :
    (TensorProduct.assoc k K V W).symm (diagonal k K δ τ (actFirst k K ρ z s)) =
      (lhsTensor k K δ.coact ρ z).rTensor W
        ((TensorProduct.assoc k K K W).symm (τ.coact.lTensor K s)) := by
  induction s with
  | tmul a x => exact lhs_step k K δ ρ z a (τ.coact x)
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Coact after crossing. -/
theorem coact_after_crossing (z : V) (x : W) :
    (TensorProduct.assoc k K V W).symm (diagonal k K δ τ (actFirst k K ρ z (τ.coact x))) =
      (lhs k K δ.coact ρ z).rTensor W (τ.coact x) := by
  have h := LinearMap.congr_fun τ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [lhs_expand, h, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp]
  rfl

variable (F : W ⊗[k] V →ₗ[k] V ⊗[k] W)
    (hF : ∀ x z, F (x ⊗ₜ[k] z) = actFirst k K ρ z (τ.coact x))

include hF in
private theorem rhs_step (a : K) (x : W) (t : K ⊗[k] V) :
    (TensorProduct.assoc k K V W).symm
        (F.lTensor K (combine (a ⊗ₜ[k] x) t)) =
      ((TensorProduct.map₂ (LinearMap.mul k K) ρ.toLinearMap).flip t).rTensor W
        ((TensorProduct.assoc k K K W).symm (a ⊗ₜ[k] τ.coact x)) := by
  induction t with
  | tmul c v =>
    rw [combine_tmul, LinearMap.lTensor_tmul, hF]
    generalize τ.coact x = s
    induction s with
    | tmul b y => rfl
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | add u v hu hv =>
    simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply, hu, hv]

include hF in
private theorem rhs_expand (z : V) (s : K ⊗[k] W) :
    (TensorProduct.assoc k K V W).symm (F.lTensor K (combine s (δ.coact z))) =
      (rhsTensor k K δ.coact ρ z).rTensor W
        ((TensorProduct.assoc k K K W).symm (τ.coact.lTensor K s)) := by
  induction s with
  | tmul a x => exact rhs_step k K τ ρ F hF a x (δ.coact z)
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

include hF in
/-- Cross after coacting. -/
theorem crossing_after_coact (z : V) (x : W) :
    (TensorProduct.assoc k K V W).symm
        (F.lTensor K (combine (τ.coact x) (δ.coact z))) =
      (rhs k K δ.coact ρ z).rTensor W (τ.coact x) := by
  have h := LinearMap.congr_fun τ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [rhs_expand k K δ τ ρ F hF, h, LinearEquiv.symm_apply_apply,
    ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

end CatLib.YetterDrinfeld
