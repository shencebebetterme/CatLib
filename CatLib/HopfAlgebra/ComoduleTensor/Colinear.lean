/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:40:44 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Basic
public import CatLib.HopfAlgebra.ComoduleTensor.Coaction

/-! # Colinearity of tensor comparisons for right coactions -/

@[expose] public section
noncomputable section
namespace CatLib.RightCoaction

open TensorProduct
open scoped ModuleCat

variable {k H U V W : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section Coalgebra
variable [AddCommGroup H] [Module k H] [Coalgebra k H]

/-- The underlying linear map preserves the two right coactions. -/
def IsColinear (ρ : RightCoaction k H V) (σ : RightCoaction k H W) (f : V →ₗ[k] W) : Prop :=
  ∀ x, f.rTensor H (ρ.coact x) = σ.coact (f x)

theorem IsColinear.id (ρ : RightCoaction k H V) : IsColinear ρ ρ LinearMap.id := by
  intro x
  simp

theorem IsColinear.comp {π : RightCoaction k H U} {ρ : RightCoaction k H V}
    {σ : RightCoaction k H W} {f : V →ₗ[k] W} {g : U →ₗ[k] V}
    (hf : IsColinear ρ σ f) (hg : IsColinear π ρ g) : IsColinear π σ (f ∘ₗ g) := by
  intro x
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hg, hf]
  rfl

theorem IsColinear.symm {ρ : RightCoaction k H V} {σ : RightCoaction k H W}
    {e : V ≃ₗ[k] W} (h : IsColinear ρ σ e.toLinearMap) :
    IsColinear σ ρ e.symm.toLinearMap := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  change _ = ρ.coact (e.symm (e x))
  rw [e.symm_apply_apply, ← show _ = σ.coact (e x) from h x, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, LinearEquiv.symm_comp]
  simp

theorem IsColinear.refl (ρ : RightCoaction k H V) :
    IsColinear ρ ρ (LinearEquiv.refl k V).toLinearMap := IsColinear.id ρ

theorem IsColinear.trans {π : RightCoaction k H U} {ρ : RightCoaction k H V}
    {σ : RightCoaction k H W} {e : U ≃ₗ[k] V} {f : V ≃ₗ[k] W}
    (he : IsColinear π ρ e.toLinearMap) (hf : IsColinear ρ σ f.toLinearMap) :
    IsColinear π σ (e.trans f).toLinearMap := hf.comp he

end Coalgebra

section Bundled
universe u
variable {K A M : Type u} [Field K] [AddCommGroup A] [Module K A] [Coalgebra K A]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : RightCoaction K A M)

theorem underlying_colinear :
    IsColinear ρ.toFiniteRightComodule.coaction ρ ρ.underlyingEquiv.toLinearMap :=
  ρ.underlyingEquiv_coact

end Bundled

section Bialgebra
variable [Ring H] [Bialgebra k H]

theorem IsColinear.tensor {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] {π : RightCoaction k H V} {π' : RightCoaction k H V'}
    {ρ : RightCoaction k H W} {ρ' : RightCoaction k H W'}
    {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} (hf : IsColinear π π' f) (hg : IsColinear ρ ρ' g) :
    IsColinear (π.tensor ρ) (π'.tensor ρ') (TensorProduct.map f g) := by
  intro z
  induction z with
  | tmul x y => rw [tensor_coact_tmul, combine_rTensor, hf, hg, map_tmul, tensor_coact_tmul]
  | add a b ha hb => simp [ha, hb]

theorem IsColinear.congr {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] {π : RightCoaction k H V} {π' : RightCoaction k H V'}
    {ρ : RightCoaction k H W} {ρ' : RightCoaction k H W'}
    {f : V ≃ₗ[k] V'} {g : W ≃ₗ[k] W'} (hf : IsColinear π π' f.toLinearMap)
    (hg : IsColinear ρ ρ' g.toLinearMap) :
    IsColinear (π.tensor ρ) (π'.tensor ρ') (TensorProduct.congr f g).toLinearMap :=
  hf.tensor hg

private theorem combine_reassoc (a : U ⊗[k] H) (b : V ⊗[k] H) (c : W ⊗[k] H) :
    (TensorProduct.assoc k U V W).toLinearMap.rTensor H (combine (combine a b) c) =
      combine a (combine b c) := by
  induction a with
  | tmul u x =>
    induction b with
    | tmul v y => induction c <;> simp_all [mul_assoc]
    | add b d hb hd => simp [hb, hd]
  | add a d ha hd => simp [ha, hd]

theorem isColinear_assoc (π : RightCoaction k H U) (ρ : RightCoaction k H V)
    (σ : RightCoaction k H W) :
    IsColinear ((π.tensor ρ).tensor σ) (π.tensor (ρ.tensor σ))
      (TensorProduct.assoc k U V W).toLinearMap := by
  intro z
  induction z with
  | tmul t w =>
    induction t with
    | tmul u v => exact combine_reassoc (π.coact u) (ρ.coact v) (σ.coact w)
    | add t s ht hs => simp only [add_tmul, map_add, ht, hs]
  | add z t hz ht => simp only [map_add, hz, ht]

theorem isColinear_lid (ρ : RightCoaction k H V) :
    IsColinear ((unit k H).tensor ρ) ρ (TensorProduct.lid k V).toLinearMap := by
  intro z
  induction z with
  | tmul r v =>
    rw [tensor_coact_tmul, unit_coact, LinearEquiv.coe_coe, lid_tmul, map_smul]
    generalize ρ.coact v = t
    induction t <;> simp_all [smul_tmul']
  | add z t hz ht => simp only [map_add, hz, ht]

theorem isColinear_rid (ρ : RightCoaction k H V) :
    IsColinear (ρ.tensor (unit k H)) ρ (TensorProduct.rid k V).toLinearMap := by
  intro z
  induction z with
  | tmul v r =>
    rw [tensor_coact_tmul, unit_coact, LinearEquiv.coe_coe, rid_tmul, map_smul]
    generalize ρ.coact v = t
    induction t <;> simp_all [smul_tmul']
  | add z t hz ht => simp only [map_add, hz, ht]

end Bialgebra
end CatLib.RightCoaction
