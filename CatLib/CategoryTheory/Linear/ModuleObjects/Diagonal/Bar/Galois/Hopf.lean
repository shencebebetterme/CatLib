/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:28:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Convolution
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Coalgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic


/-! # The Galois map for an arbitrary Hopf algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Galois
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [HopfAlgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
open HopfAlgebra

variable (k H)

theorem translation_id : translation (LinearMap.id : H →ₗ[k] H) = standard k H := by
  rw [translation, LinearMap.rTensor_id, LinearMap.id_comp]
  rfl

/-- The two convolution identities give an inverse on the whole tensor
product. No inverse of the antipode is needed. -/
def standardEquiv : T₂ ≃ₗ[k] T₂ where
  __ := standard k H
  invFun := translation (antipode k)
  left_inv := by
    rw [← translation_id]
    exact translation_cancel _ _ (mul_antipode_lTensor_comul (R := k) (A := H))
  right_inv := by
    rw [← translation_id]
    exact translation_cancel _ _ (mul_antipode_rTensor_comul (R := k) (A := H))

theorem standard_bijective : Function.Bijective (standard k H) := (standardEquiv k H).bijective

variable {k H}

/-- For all unit twists, in particular for the module coalgebra above. -/
theorem galois (x : (T₂)ˣ) : Function.Bijective (canonical (right x.inv)) :=
  (twist_bijective x).mpr (standard_bijective k H)

/-- The Galois hypothesis recovers invertibility from any equivariant
coproduct on a regular module. -/
theorem galois_iff {d : H →ₗ[k] T₂} (h : Equivariant d) :
    Function.Bijective (canonical d) ↔ IsUnit (d 1) :=
  bijective_iff h (standard_bijective k H)

end CatLib.ModuleObjects.Diagonal.Bar.Galois
