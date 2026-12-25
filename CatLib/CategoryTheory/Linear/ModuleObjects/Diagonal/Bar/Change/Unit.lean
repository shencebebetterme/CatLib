/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:04:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Transfer


/-! # The unit comparison for an unnormalized twist

The common scalar of the two partial counits acts on the unit. With
the inverse twist as tensorator the unit laws are cancellation identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Change
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
local notation "𝒱" => Ground k
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
variable (x : (H ⊗[k] H)ˣ) (h : TwistEquation k x)

include h in
theorem scalar_counits :
    (ε).toLinearMap.rTensor H x.val = algebraMap k (k ⊗[k] H) (weight x).val ∧
    (ε).toLinearMap.lTensor H x.val = algebraMap k (H ⊗[k] k) (weight x).val := by
  have p := counits_scalar x h
  exact ⟨(Algebra.TensorProduct.lid k H).injective
      (p.1.trans ((Algebra.TensorProduct.lid k H).commutes _).symm),
    (Algebra.TensorProduct.rid k k H).injective
      (p.2.trans ((Algebra.TensorProduct.rid k k H).commutes _).symm)⟩

variable (X : ModuleObjects k H C)

include h in
theorem left_scalar :
    ((external (unit k H C) X).ρ x.val).asHom = (weight x).val • 𝟙 (𝟙_ C ⊗ X.obj) := by
  unfold unit
  rw [external_left, (scalar_counits x h).1, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rfl

include h in
theorem right_scalar :
    ((external X (unit k H C)).ρ x.val).asHom = (weight x).val • 𝟙 (X.obj ⊗ 𝟙_ C) := by
  unfold unit
  rw [external_right, (scalar_counits x h).2, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rfl

variable (C) in
/-- The unit isomorphism scales by the common partial counit. -/
def scalarUnit : 𝟙_ _ ≅ (transfer C x h).obj (𝟙_ _) where
  hom := (weight x).val • (unitIso C x h).hom
  inv := (weight x).inv • (unitIso C x h).inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Iso.hom_inv_id, smul_smul, Units.val_inv, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id, smul_smul, Units.inv_val, one_smul]

end CatLib.ModuleObjects.Diagonal.Bar.Change
