/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:10:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Determinant.Regular
public import CatLib.HopfAlgebra.QuantumDouble.UniversalRBasis

/-! # The first mixed hexagon of the canonical element -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Det
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

open WithConv Coalgebra QuantumDouble
variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

def outer : A ⊗[k] B →ₐ[k] (A ⊗[k] A) ⊗[k] B :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k B)

def innerLeg : A ⊗[k] B →ₐ[k] (A ⊗[k] A) ⊗[k] B :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k B)

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "T" => Units.val (canonical k H)
attribute [local instance] dualCopHopfAlgebra

theorem hexagon :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k D) (T) =
      outer (T) * innerLeg (T) := by
  classical
  let b := finBasis k H
  let d := coordinateBasis k H b
  have exp : (T) = ∑ i, b i ⊗ₜ[k] d i := by
    simpa only [d, coordinateBasis_apply] using canonical_eq_sum k H b
  have term (i) :
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k D) (b i ⊗ₜ[k] d i) =
        ∑ p : _ × _, ((d p.1 * d p.2).ofConv (b i)) •
          ((b p.1 ⊗ₜ[k] b p.2) ⊗ₜ[k] d i) := by
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
      comul_in_basis k H b, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul', d, coordinateBasis_apply]
  rw [exp, map_sum, map_sum, map_sum]
  simp_rw [term]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum, innerLeg, outer, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, AlgHom.id_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (TensorProduct.mk k (H ⊗[k] H) (D) (b i ⊗ₜ[k] b j))
    (d.sum_repr (d i * d j))
  simpa only [map_sum, map_smul, TensorProduct.mk_apply, d, coordinateBasis_repr] using h

end CatLib.HopfExponent.Det
