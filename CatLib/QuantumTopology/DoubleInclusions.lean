/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:53:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalR
public import CatLib.HopfAlgebra.DrinfeldDoubleInclusion
public import CatLib.HopfAlgebra.DoubleCenter.Action
import CatLib.HopfAlgebra.DoubleFactorizable

/-! # The two generating Hopf subalgebras in the tensor-product model

The ordinary inclusion is the second tensor factor. The first is the
coopposite dual. In the opposite order the products of their images
still form a linear coordinate system, and the canonical tensors agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra WithConv Hopf.DrinfeldDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "A₀" => Hopf.DrinfeldDouble k H
attribute [local instance] dualCopHopfAlgebra

theorem dualComul_eq (φ : D) : dualComul k H φ = Hopf.Dual.comul k H φ := by
  have h (t : D ⊗[k] D) : dualPair k H t = Hopf.Dual.dualDistrib k H t := by
    induction t with
    | tmul f g =>
      apply TensorProduct.ext'
      intro x y
      rw [dualPair_tmul, Hopf.Dual.dualDistrib_tmul]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  apply (dualPair k H).injective
  rw [h (Hopf.Dual.comul k H φ)]
  apply TensorProduct.ext'
  intro x y
  rw [dualComul_apply, Hopf.Dual.dualDistrib_comul_tmul]
  rfl

/-- The second inclusion, with CatLib's coopposite dual as source. -/
def dualInclusionAlgHom : D →ₐ[k] (A₀) := inlAlgHom k H

def dualInclusionBialgHom : D →ₐc[k] (A₀) :=
  BialgHom.ofAlgHom (dualInclusionAlgHom k H)
    (AlgHom.ext fun φ => by
      change (TensorProduct.lid k k).toLinearMap
        (Hopf.Dual.counit k H φ ⊗ₜ[k] Coalgebra.counit (R := k) (1 : H)) = φ.ofConv 1
      rw [Bialgebra.counit_one]
      exact mul_one _)
    (AlgHom.ext fun φ => by
      change TensorProduct.map (dualInclusionAlgHom k H).toLinearMap
          (dualInclusionAlgHom k H).toLinearMap (Coalgebra.comul (R := k) (A := D) φ) =
        Hopf.DrinfeldDouble.comul k H (inl k H φ)
      rw [dualCop_comul, dualCopComul, LinearMap.comp_apply, dualComul_eq]
      exact (comul_inl k H φ).symm)

@[simp] theorem dualInclusionBialgHom_apply (φ : D) :
    dualInclusionBialgHom k H φ = inl k H φ := rfl

local notation "i₀" => BialgHom.toAlgHom (inrBialgHom k H)
local notation "j₀" => BialgHom.toAlgHom (dualInclusionBialgHom k H)

theorem tensorModel_ordered :
    Function.Bijective (OrderedPresentation.ordered i₀ j₀) := by
  have eq : OrderedPresentation.ordered i₀ j₀ = mulInrInl k H := by
    apply TensorProduct.ext'
    intro x y
    rfl
  rw [eq]
  exact mulInrInl_bijective k H

theorem tensorModel_R : (canonicalImage k H i₀ j₀).val = rMatrix k H := by
  let b := Module.finBasis k H
  rw [canonicalImage_eq_sum k H b, rMatrix_eq_sum k H b]
  rfl

theorem tensorModel_intertwines (a : H) :
    (canonicalImage k H i₀ j₀).val * Algebra.TensorProduct.map i₀ i₀ (Coalgebra.comul a) =
      Algebra.TensorProduct.map i₀ i₀ (TensorProduct.comm k H H (Coalgebra.comul a)) *
        (canonicalImage k H i₀ j₀).val := by
  rw [tensorModel_R]
  change rMatrix k H * TensorProduct.map (inr k H) (inr k H) (Coalgebra.comul a) =
    TensorProduct.map (inr k H) (inr k H) _ * _
  rw [TensorProduct.map_comm, ← comul_inr]
  exact rMatrix_mul_comul k H _

end CatLib.QuantumDouble
