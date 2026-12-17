/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:19:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldUnit
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Conjugation by the Drinfeld element

The coopposite Hopf algebra has inverse antipode. On the other hand its
coproduct is the twist by R₂₁, so uniqueness of the convolution inverse
identifies its antipode with x ↦ u⁻¹ S(x) u.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorLeg TensorProduct HopfAlgebra QuasiBialgebra TwistedBy
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "S" => antipode k (A := H)
local notation "J" => flipUnit q.R
local notation "u" => q.drinfeldUnit

theorem flipped_twistedDelta (x : H) : ((J)⁻¹).val * (Δ) x * (J).val = (σ) ((Δ) x) := by
  have h := congrArg (σ) (q.intertwines x)
  change (σ) ((σ) ((Δ) x)) = _ at h
  rw [show (σ) ((σ) ((Δ) x)) = (Δ) x from (σ).symm_apply_apply _, map_mul, map_mul] at h
  change (Δ) x = (J).val * (σ) ((Δ) x) * ((J)⁻¹).val at h
  calc _ = ((J)⁻¹).val * ((J).val * (σ) ((Δ) x) * ((J)⁻¹).val) * (J).val := by
             exact congrArg (fun a => ((J)⁻¹).val * a * (J).val) h
       _ = _ := by simp [mul_assoc]

theorem inverse_antipode_conjugate (x : H) :
    q.antipode_bijective.inverse x = (u).inv * (S x * (u).val) := by
  let := Coopposite.hopfAlgebra q.antipode_bijective
  let f : Coopposite H →ₗ[k] Coopposite H := antipodeMap (H := H) q.flipped_isTwist
  have hf : WithConv.toConv f * WithConv.toConv LinearMap.id = 1 := by
    ext y
    change contract (antipodeMap (H := H) q.flipped_isTwist) LinearMap.id ((σ) ((Δ) (Coopposite.uncoop y))) = _
    rw [← q.flipped_twistedDelta]
    exact left_antipode_identity q.flipped_isTwist _
  exact (DFunLike.congr_fun (eq_antipode_of_convMul_id_eq_one hf) (Coopposite.of x)).symm

/-- Part (iv) of 8.9.5 in arbitrary dimension. -/
theorem antipode_sq_conjugate (x : H) : S (S x) = (u).val * x * (u).inv := by
  have h := q.inverse_antipode_conjugate (S x)
  rw [q.antipode_bijective.inverse_antipode] at h
  calc _ = (u).val * ((u).inv * (S (S x) * (u).val)) * (u).inv := by simp [mul_assoc]
       _ = _ := by rw [← h]

end CatLib.QuasitriangularStructure
