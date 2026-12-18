/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:49:23 +08:00
-/
module

public import CatLib.HopfAlgebra.RelativeModular.Winding

/-! # Right integral duality and a relative Frobenius functional -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExtension
open Coalgebra HopfAlgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

def functional : H →ₗ[k] k :=
  (exists_dual_leftIntegral k H).choose.ofConv ∘ₗ antipode k

/-- Duality sending a to the functional on the right factor. -/
def pairing : H ≃ₗ[k] Module.Dual k H :=
  let S := LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)
  let p := (exists_dual_leftIntegral k H).choose_spec
  S.trans ((LinearEquiv.ofBijective _ (form_bijective k H p.1 p.2)).trans S.dualMap)

theorem pairing_apply (x y : H) : pairing k H x y = functional k H (x * y) := by
  simp only [functional, LinearMap.comp_apply, antipode_mul_antidistrib]
  rfl

theorem separate {x y : H} (h : ∀ z, functional k H (x*z) = functional k H (y*z)) :
    x = y := by
  apply (pairing k H).injective
  exact LinearMap.ext fun z => by rw [pairing_apply, pairing_apply, h]

theorem rotate (x y : H) : functional k H (antipode k (antipode k x) * y) =
    functional k H (y * wind k H (modular k H) x) := by
  let r := ℛ k x
  rw [functional, LinearMap.comp_apply, LinearMap.comp_apply, antipode_mul_antidistrib,
    nakayama k H (exists_dual_leftIntegral k H).choose_spec.1 (antipodeRepr k H r),
    wind_apply _ _ _ r, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, antipode_mul_antidistrib]
  rfl

variable {B A : Type*} [Ring B] [Ring A]
    [HopfAlgebra k B] [HopfAlgebra k A] [FiniteDimensional k B] [FiniteDimensional k A]
    (f : B →ₐc[k] A)

/-- The relative functional is the transpose of restriction under integral duality. -/
def transfer : A →ₗ[k] B :=
  (pairing k B).symm.toLinearMap ∘ₗ f.toAlgHom.toLinearMap.dualMap ∘ₗ
    (pairing k A).toLinearMap

theorem transfer_apply (x : A) (b : B) :
    functional k B (transfer k f x * b) = functional k A (x * f b) := by
  rw [← pairing_apply, ← pairing_apply, transfer, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

theorem transfer_right (x : A) (b : B) :
    transfer k f (x * f b) = transfer k f x * b := by
  apply separate k B
  intro c
  rw [transfer_apply, mul_assoc (transfer _ _ _), transfer_apply, map_mul f, mul_assoc]

theorem transfer_left (b : B) (x : A) :
    transfer k f (f b * x) = beta k f b * transfer k f x := by
  obtain ⟨d, rfl⟩ := (finite_antipode_bijective k B).surjective b
  obtain ⟨e, rfl⟩ := (finite_antipode_bijective k B).surjective d
  have h : beta k f (antipode k (antipode k e)) =
      antipode k (antipode k (beta k f e)) := wind_square _ _ _ _
  apply separate k B
  intro c
  rw [transfer_apply, mul_assoc, ← antipode_bialgHom, ← antipode_bialgHom,
    rotate, h, mul_assoc (antipode k _), rotate, mul_assoc (transfer _ _ _), transfer_apply, map_mul f, beta_wind,
    mul_assoc]

end CatLib.HopfExtension
