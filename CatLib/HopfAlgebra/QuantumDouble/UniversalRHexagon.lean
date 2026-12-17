/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:14:36 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalRBasis

/-! # Hexagon identities for the canonical R-matrix

Only the bialgebra maps from the two factors enter these calculations.
The opposite coproduct on the dual determines the order in the second
hexagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module WithConv Coalgebra TensorLeg
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
attribute [local instance] dualCopHopfAlgebra
variable {B : Type*} [Ring B] [Bialgebra k B] (i : H →ₐc[k] B) (j : WithConv (Module.Dual k H) →ₐc[k] B)
include j
local notation "δ" => Bialgebra.comulAlgHom k B

/-- The first hexagon of (8.8). -/
theorem canonicalImage_deltaFirst :
    deltaFirst (δ) (canonicalImage k H i.toAlgHom j.toAlgHom).val =
      outerTwo (canonicalImage k H i.toAlgHom j.toAlgHom).val *
        lastTwo (canonicalImage k H i.toAlgHom j.toAlgHom).val := by
  classical
  let b := Module.finBasis k H
  let d := coordinateBasis k H b
  let a x := i (b x)
  let f x := j (d x)
  have exp : (canonicalImage k H i.toAlgHom j.toAlgHom).val = ∑ x, a x ⊗ₜ[k] f x := by
    simpa only [a, f, d, coordinateBasis_apply, BialgHom.coe_toAlgHom] using
      canonicalImage_eq_sum k H b i.toAlgHom j.toAlgHom
  have term (x) : deltaFirst (δ) (a x ⊗ₜ[k] f x) = ∑ p : _ × _,
      ((d p.1 * d p.2).ofConv (b x)) • (a p.1 ⊗ₜ[k] (a p.2 ⊗ₜ[k] f x)) := by
    change TensorProduct.assoc k B B B (comul (i (b x)) ⊗ₜ[k] f x) = _
    rw [← CoalgHomClass.map_comp_comul_apply i, comul_in_basis k H b]
    simp only [map_sum, map_smul, TensorProduct.map_tmul, TensorProduct.sum_tmul,
      TensorProduct.smul_tmul', TensorProduct.assoc_tmul]
    simp only [a, f, d, coordinateBasis_apply, BialgHom.coe_toLinearMap]
  rw [exp, map_sum, map_sum, map_sum]
  simp_rw [term]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum, lastTwo, outerTwo_tmul,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  have h := d.sum_repr (d x * d y)
  let L := (TensorProduct.mk k B _ (a x)).comp
    ((TensorProduct.mk k B B (a y)).comp j.toAlgHom.toLinearMap)
  have eq := congrArg L h
  simpa only [map_sum, map_smul, LinearMap.comp_apply, TensorProduct.mk_apply,
    AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom, map_mul, coordinateBasis_repr, d, f, L] using eq

/-- The second hexagon of (8.8), with the multiplication in reverse leg order. -/
theorem canonicalImage_deltaLast :
    deltaLast (δ) (canonicalImage k H i.toAlgHom j.toAlgHom).val =
      outerTwo (canonicalImage k H i.toAlgHom j.toAlgHom).val *
        firstTwo (canonicalImage k H i.toAlgHom j.toAlgHom).val := by
  classical
  let b := Module.finBasis k H
  let d := coordinateBasis k H b
  let a x := i (b x)
  let f x := j (d x)
  have exp : (canonicalImage k H i.toAlgHom j.toAlgHom).val = ∑ x, a x ⊗ₜ[k] f x := by
    simpa only [a, f, d, coordinateBasis_apply, BialgHom.coe_toAlgHom] using
      canonicalImage_eq_sum k H b i.toAlgHom j.toAlgHom
  have term (x) : deltaLast (δ) (a x ⊗ₜ[k] f x) = ∑ p : _ × _,
      b.coord x (b p.2 * b p.1) • (a x ⊗ₜ[k] (f p.1 ⊗ₜ[k] f p.2)) := by
    change a x ⊗ₜ[k] comul (j (d x)) = _
    rw [← CoalgHomClass.map_comp_comul_apply j, dualCop_comul, dualCop_in_basis k H b]
    simp only [map_sum, map_smul, TensorProduct.map_tmul, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul]
    simp only [a, f, d, coordinateBasis_apply, ofConv_toConv, BialgHom.coe_toLinearMap]
  rw [exp, map_sum, map_sum, map_sum]
  simp_rw [term]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum, firstTwo, outerTwo_tmul,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  let L := (TensorProduct.mk k B _).flip (f y ⊗ₜ[k] f x) ∘ₗ i.toAlgHom.toLinearMap
  have eq := congrArg L (b.sum_repr (b x * b y))
  simpa only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom,
    map_mul, Basis.coord_apply, a, L] using eq

end CatLib.QuantumDouble
