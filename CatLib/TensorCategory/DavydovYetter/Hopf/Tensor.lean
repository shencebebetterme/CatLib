/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:33:38 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Reconstruct
public import CatLib.HopfAlgebra.YetterDrinfeld.LeftComodule

/-! # The coaction of tensor products and the unit in the relative center
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H

variable (A B : RelativeCenter (forgetFinite k H))

/-- The relative center multiplies coaction coefficients left to right. -/
theorem coefficient_tensor (x : A.1) (y : B.1) :
    coefficient k H (A ⊗ B) (x ⊗ₜ[k] y) =
      LeftCoaction.combine (coefficient k H A x) (coefficient k H B y) := by
  let f : A.1 ⊗[k] H →ₗ[k] H ⊗[k] A.1 := (A.2.β (L)).hom.hom.hom
  change TensorProduct.assoc k H A.1 B.1 (f.rTensor B.1
    ((TensorProduct.assoc k A.1 H B.1).symm (x ⊗ₜ[k] (coefficient k H B y)))) = _
  generalize coefficient k H B y = t
  induction t with
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  | tmul h y =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
    have e : f (x ⊗ₜ[k] h) = (LinearMap.mulRight k h).rTensor A.1 (coefficient k H A x) :=
      beta_apply k H A (L) x h
    rw [e]
    generalize coefficient k H A x = t
    induction t with
    | tmul a z => rfl
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hs, ht]

/-- The tensor unit corresponds to the trivial coaction. -/
theorem coefficient_unit (x : k) :
    coefficient k H (𝟙_ (RelativeCenter (forgetFinite k H))) x = (1 : H) ⊗ₜ[k] x := by
  change (TensorProduct.rid k H).symm (TensorProduct.lid k H (x ⊗ₜ[k] (1 : H))) = _
  simp only [TensorProduct.lid_tmul, TensorProduct.rid_symm_apply,
    TensorProduct.smul_tmul, smul_eq_mul, mul_one]

end CatLib.DavydovYetter.Hopf
