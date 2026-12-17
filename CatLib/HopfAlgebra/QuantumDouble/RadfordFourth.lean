/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:42:15 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Winding

/-! # Radford's fourth-power formula in the quantum double -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "S" => antipode k (A := H)
local notation "q" => quasitriangular k H
local notation "a" => drinfeldDistinguished k H
local notation "χ" => drinfeldCharacter k H
attribute [local instance] dualCopHopfAlgebra

def algebraGroupLikeUnits : GroupLike k H →* (B)ˣ :=
  (Units.map (ofAlgebra k H).toMonoidHom).comp (GroupLike.toUnits k (A := H))

def dualGroupLikeUnits : GroupLike k D →* (B)ˣ :=
  (Units.map (ofDual k H).toMonoidHom).comp (GroupLike.toUnits k (A := D))

theorem drinfeldG_eq_units :
    (q).drinfeldG = algebraGroupLikeUnits k H (a) * (dualGroupLikeUnits k H (χ))⁻¹ := by
  apply Units.ext
  exact drinfeldG_factors k H

/-- EGNO 8.9.7. Conjugate by the inverse distinguished grouplike in H,
then apply the coadjoint action of the distinguished character. -/
theorem radford_fourth (x : H) :
    S (S (S (S x))) = winding k H (χ) (((a)⁻¹).val * x * (a).val) := by
  apply ofAlgebra_injective k H
  simp only [← antipode_ofAlgebra]
  rw [(q).antipode_fourth, drinfeldG_eq_units]
  let h := character_mul_generator k H (χ) (((a)⁻¹).val * x * (a).val)
  let A := algebraGroupLikeUnits k H (a)
  let K := dualGroupLikeUnits k H (χ)
  change K.val * A.inv * ofAlgebra k H x * (A.val * K.inv) = _
  calc _ = (ofDual k H (χ).val * ofAlgebra k H (((a)⁻¹).val * x * (a).val)) * K.inv := by
             simp only [map_mul, mul_assoc]
             rfl
       _ = _ := by
             rw [h, mul_assoc]
             change _ * (K.val * K.inv) = _
             rw [K.val_inv, mul_one]

end CatLib.QuantumDouble
