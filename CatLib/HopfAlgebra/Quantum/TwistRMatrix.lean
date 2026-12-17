/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:31:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # The universal R-matrix under a twist

EGNO uses the twisted coproduct J⁻¹ Δ J. Its corresponding crossing
has coefficient (J₂₁)⁻¹ R J. These identities do not require a
finite-dimensional algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLeg

open TensorProduct
variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
local notation "T₂" => H ⊗[k] H

/-- Exchange the two legs of an invertible tensor. -/
def flipUnit : T₂ˣ →* T₂ˣ :=
  Units.map (Algebra.TensorProduct.comm k H H).toMonoidHom

@[simp] theorem flipUnit_flipUnit (t : T₂ˣ) : flipUnit (flipUnit t) = t := by
  apply Units.ext
  exact (Algebra.TensorProduct.comm k H H).symm_apply_apply t.val

/-- The change of the crossing under the tensorator J. -/
def twistR (J R : T₂ˣ) : T₂ˣ := (flipUnit J)⁻¹ * R * J

theorem twistR_isTriangular_iff (J R : T₂ˣ) :
    (twistR J R)⁻¹ = flipUnit (twistR J R) ↔ R⁻¹ = flipUnit R := by
  simp only [twistR, mul_inv_rev, inv_inv, map_mul, map_inv, flipUnit_flipUnit, mul_assoc]
  exact ⟨fun h => mul_right_cancel (mul_left_cancel h), fun h => by rw [h]⟩

/-- Conjugate an algebra coproduct by the normalized tensor of a twist. -/
def conjugateDelta (δ : H →ₐ[k] T₂) (J : T₂ˣ) : H →ₐ[k] T₂ where
  toFun x := (J⁻¹).val * δ x * J.val
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc]
    simp

@[simp] theorem conjugateDelta_apply (δ : H →ₐ[k] T₂) (J : T₂ˣ) (x : H) :
    conjugateDelta δ J x = (J⁻¹).val * δ x * J.val := rfl

/-- The twisted crossing conjugates the twisted coproduct to its opposite. -/
theorem twistR_intertwines (δ : H →ₐ[k] T₂) (J R : T₂ˣ)
    (hR : ∀ x, Algebra.TensorProduct.comm k H H (δ x) = R.val * δ x * (R⁻¹).val)
    (x : H) :
    Algebra.TensorProduct.comm k H H (conjugateDelta δ J x) =
      (twistR J R).val * conjugateDelta δ J x * ((twistR J R)⁻¹).val := by
  simp only [conjugateDelta_apply, map_mul, hR, twistR, mul_inv_rev, inv_inv,
    Units.val_mul, mul_assoc]
  change ((flipUnit J)⁻¹).val * _ = _
  simp
  rfl

end CatLib.TensorLeg
