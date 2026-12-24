/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:27:11 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteComodule
public import Mathlib.LinearAlgebra.Projection

/-! # Restriction and descent of left coactions by coefficient tests -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoaction
open Coalgebra WithConv
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H M N : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

private theorem eval_counit (z : H ⊗[k] M) :
    TensorProduct.lid k M ((Coalgebra.counit (R := k)).rTensor M z) =
      CatLib.contractLeft M Coalgebra.counit z := by
  induction z with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul => simp

variable (δ : LeftCoaction k H M)

def coeff (a : H →ₗ[k] k) : M →ₗ[k] M := CatLib.contractLeft M a ∘ₗ δ.coact

@[simp] theorem coeff_counit (x : M) : δ.coeff Coalgebra.counit x = x := by
  have e : (Coalgebra.counit (R := k)).rTensor M (δ.coact x) = 1 ⊗ₜ[k] x :=
    LinearMap.congr_fun δ.counit x
  rw [coeff,LinearMap.comp_apply,← eval_counit,e,TensorProduct.lid_tmul,one_smul]

theorem coeff_mul (a b : H →ₗ[k] k) (x : M) :
    δ.coeff b (δ.coeff a x) = δ.coeff (toConv a * toConv b).ofConv x := by
  have e := LinearMap.congr_fun δ.coassoc x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at e
  simp only [coeff,LinearMap.comp_apply]
  rw [← contractLeft_lTensor a δ.coact, e,convolution_contractLeft]

/-- It suffices to test the two coaction identities against linear forms. -/
def ofCoeffs (d : N →ₗ[k] H ⊗[k] N)
    (unit : ∀ y, CatLib.contractLeft N Coalgebra.counit (d y) = y)
    (mul : ∀ (a b : H →ₗ[k] k) y,
      CatLib.contractLeft N b (d (CatLib.contractLeft N a (d y))) =
        CatLib.contractLeft N (toConv a * toConv b).ofConv (d y)) : LeftCoaction k H N where
  coact := d
  counit := by
    apply LinearMap.ext
    intro y
    apply (TensorProduct.lid k N).injective
    rw [LinearMap.comp_apply,eval_counit,unit,TensorProduct.mk_apply,TensorProduct.lid_tmul,one_smul]
  coassoc := by
    refine LinearMap.ext fun y => contractLeft_ext fun a => contractLeft_ext fun b => ?_
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,contractLeft_lTensor,
      convolution_contractLeft,mul]

/-- Restrict the coaction along an injection with stable image. -/
theorem restrict (i : N →ₗ[k] M) (hi : Function.Injective i)
    (stable : ∀ a y, δ.coeff a (i y) ∈ i.range) :
    ∃ γ : LeftCoaction k H N, ∀ y, i.lTensor H (γ.coact y) = δ.coact (i y) := by
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective hi)
  let d := p.lTensor H ∘ₗ δ.coact ∘ₗ i
  have e (a : H →ₗ[k] k) (y : N) :
      i (CatLib.contractLeft N a (d y)) = δ.coeff a (i y) := by
    simp only [d,LinearMap.comp_apply,contractLeft_lTensor]
    change i (p (δ.coeff a (i y))) = _
    obtain ⟨z,hz⟩ := stable a y
    rw [← hz,show p (i z) = z from LinearMap.congr_fun hp z]
  have u (y) : CatLib.contractLeft N Coalgebra.counit (d y) = y := hi ((e _ y).trans (δ.coeff_counit _))
  refine ⟨ofCoeffs d u (fun a b y => hi (by rw [e,e,e,coeff_mul])),fun y => ?_⟩
  exact contractLeft_ext fun a => (contractLeft_lTensor a i (d y)).trans (e a y)

/-- Descend the coaction along a surjection with stable kernel. -/
theorem descend (p : M →ₗ[k] N) (hp : Function.Surjective p)
    (stable : ∀ a x, p x = 0 → p (δ.coeff a x) = 0) :
    ∃ γ : LeftCoaction k H N, ∀ x, γ.coact (p x) = p.lTensor H (δ.coact x) := by
  obtain ⟨i,hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let d := p.lTensor H ∘ₗ δ.coact ∘ₗ i
  have e (a : H →ₗ[k] k) (x : M) :
      CatLib.contractLeft N a (d (p x)) = p (δ.coeff a x) := by
    have h := stable a (i (p x) - x) (by rw [map_sub,show p (i (p x)) = p x from
      LinearMap.congr_fun hi _,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at h
    simp only [d,LinearMap.comp_apply,contractLeft_lTensor]
    exact h
  have u (y) : CatLib.contractLeft N Coalgebra.counit (d y) = y := by
    obtain ⟨x,rfl⟩ := hp y
    rw [e,coeff_counit]
  refine ⟨ofCoeffs d u ?_,fun x => contractLeft_ext fun a =>
    (e a x).trans (contractLeft_lTensor a p (δ.coact x)).symm⟩
  intro a b y
  obtain ⟨x,rfl⟩ := hp y
  rw [e,e,e,coeff_mul]

end CatLib.LeftCoaction
