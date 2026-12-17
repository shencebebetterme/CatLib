/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:14:35 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual

/-!
# The contraction in EGNO (7.62)–(7.63)

A tensor with the cyclicity property of Proposition 7.18.14 is invariant
under the coadjoint contraction from the double cross relation. The
calculation uses arbitrary finite coproduct presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
local notation "S" => antipode k (A := H)

/-- The cyclic shift on two legs in Proposition 7.18.14. -/
def integralRotation : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (S ∘ₗ S).rTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap

@[simp] theorem integralRotation_tmul (a b : H) :
    integralRotation k H (a ⊗ₜ[k] b) = S (S b) ⊗ₜ[k] a := rfl

/-- Contract the last two legs against the functional evaluated on their
product, with the specified linear map on the last factor. -/
private def outer (f : Module.Dual k H) (s : H →ₗ[k] H) :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ
    (f ∘ₗ LinearMap.mul' k H ∘ₗ s.lTensor H).lTensor H

private theorem outer_tmul (f : Module.Dual k H) (s : H →ₗ[k] H) (a b c : H) :
    outer k H f s (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = f (b * s c) • a := rfl

variable {ι : Type*} {κ : ι → Type*}

private theorem contract_antipode (f : Module.Dual k H) (x : H) (r : Coalgebra.Repr k x ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      f ((s i).right j * S (r.right i)) • (s i).left j = f 1 • x := by
  let t (i : ι) := ℛ k (r.right i)
  have eq := congrArg (outer k H f S) (sum_tmul_tmul_eq r s t)
  simp only [map_sum, outer_tmul] at eq
  rw [eq]
  have each (i : ι) :
      ∑ j ∈ (t i).index, f ((t i).left j * S ((t i).right j)) • r.left i =
        f 1 • (counit (R := k) (r.right i) • r.left i) := by
    rw [← Finset.sum_smul, ← map_sum, sum_mul_antipode_eq_smul, map_smul, smul_eq_mul,
      mul_smul, smul_comm]
  have e := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq r)
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at e
  simp only [each, ← Finset.smul_sum, e]

variable [FiniteDimensional k H]
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)

private def crossContraction (f : Module.Dual k H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  outer k H f S⁻.toLinearMap ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
    (TensorProduct.comm k H (H ⊗[k] H)).toLinearMap

private theorem crossContraction_tmul (f : Module.Dual k H) (a b c : H) :
    crossContraction k H f (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = f (c * S⁻ a) • b := rfl

/-- The scalar contraction in (7.63) after applying (7.46) to the product
of two integrals. Cyclicity is only needed for the original coproduct. -/
theorem integral_contraction (f : Module.Dual k H) (x : H)
    (rot : comul (R := k) x = integralRotation k H (comul (R := k) x))
    (r : Coalgebra.Repr k x ι) (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      f (r.right i * S⁻ ((s i).left j)) • (s i).right j = f 1 • x := by
  let Δ := comul (R := k) (A := H)
  have eq : TensorProduct.assoc k H H H (Δ.rTensor H (Δ x)) =
      Δ.lTensor H (integralRotation k H (Δ x)) := by
    rw [show integralRotation k H (Δ x) = Δ x from rot.symm]
    exact coassoc_apply x
  apply_fun crossContraction k H f at eq
  unfold Δ at eq
  rw [← r.eq] at eq
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    integralRotation_tmul, ← (s _).eq, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.assoc_tmul, crossContraction_tmul, HasBijectiveAntipode.inverse_antipode] at eq
  exact eq.trans (contract_antipode k H f x r s)

end CatLib.QuantumDouble
