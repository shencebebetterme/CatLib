/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:26:36 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Regular


/-! # The counit of the one-sided twist on the regular module
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Galois
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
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
variable (x : (H ⊗[k] H)ˣ)

theorem first_delta (a : H) : firstEps k H (Δ a) = a := by
  change TensorProduct.lid k H ((counit (R := k)).rTensor H (comul a)) = _
  rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

theorem last_delta (a : H) : lastEps k H (Δ a) = a := by
  change TensorProduct.rid k H ((counit (R := k)).lTensor H (comul a)) = _
  rw [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- The scalar from the two partial counits corrects the module coalgebra counit. -/
def augmentation : H →ₗ[k] k := (weight x).val • counit

theorem normalized_augmentation (hx : Normalized k x) :
    augmentation x = counit (R := k) := by
  rw [augmentation, weight_apply, hx.1, map_one, one_smul]

theorem cancel_scalar (p : T₂ →ₐ[k] H) (h : p x.val = algebraMap k H (weight x).val)
    (a : H) : (weight x).val • (a * p x.inv) = a := by
  rw [Algebra.smul_def, ← mul_assoc, Algebra.commutes, mul_assoc, ← h, ← map_mul,
    x.val_inv, map_one, mul_one]

theorem left_counit (hx : TwistEquation k x) (a : H) :
    (augmentation x).rTensor H (right x.inv a) = 1 ⊗ₜ[k] a := by
  apply (TensorProduct.lid k H).injective
  rw [augmentation, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
    TensorProduct.lid_tmul, one_smul]
  change (weight x).val • firstEps k H (Δ a * x.inv) = _
  rw [map_mul, first_delta, cancel_scalar x _ (counits_scalar x hx).1]

theorem right_counit (hx : TwistEquation k x) (a : H) :
    (augmentation x).lTensor H (right x.inv a) = a ⊗ₜ[k] 1 := by
  apply (TensorProduct.rid k H).injective
  rw [augmentation, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
    TensorProduct.rid_tmul, one_smul]
  change (weight x).val • lastEps k H (Δ a * x.inv) = _
  rw [map_mul, last_delta, cancel_scalar x _ (counits_scalar x hx).2]

/-- The coalgebra with coproduct Δ(−) x⁻¹ and the corresponding counit. -/
@[instance_reducible] def coalgebra (hx : TwistEquation k x) : Coalgebra k H where
  comul := right x.inv
  counit := augmentation x
  coassoc := LinearMap.ext ((coassoc_inv x).mpr hx)
  rTensor_counit_comp_comul := LinearMap.ext (left_counit x hx)
  lTensor_counit_comp_comul := LinearMap.ext (right_counit x hx)

end CatLib.ModuleObjects.Diagonal.Bar.Galois
