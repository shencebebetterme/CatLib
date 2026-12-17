/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:17:37 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.GammaCoaction

/-! # The dual action on a tensor product in the center

Mathlib's half-braiding moves the regular representation to the left. Its
two coefficients multiply in the order of the tensor factors. The inverse
antipode in the dual action reverses this order, giving precisely the
coopposite coproduct of EGNO 7.14.8(ii).
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory Module WithConv FiniteModuleRep HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)

section
variable (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Contract a coefficient tensor against a functional precomposed with the
inverse antipode. This is linear in the tensor as well as in the functional. -/
private def dualContract : H ⊗[k] V →ₗ[k] D →ₗ[k] V :=
  (LinearMap.llcomp k (H ⊗[k] V) (k ⊗[k] V) V (TensorProduct.lid k V).toLinearMap ∘ₗ
    LinearMap.rTensorHom V ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
      (dualCopAntipode k H).toLinearMap).flip

private theorem dualContract_tmul (x : H) (v : V) (φ : D) :
    dualContract k H V (x ⊗ₜ[k] v) φ = (dualCopAntipode k H φ).ofConv x • v := rfl

/-- Multiplying the two coefficients and then applying the inverse antipode
has the same effect as using the coopposite dual coproduct. -/
private theorem dualContract_mul (x y : H) (v : V) (w : W) (φ : D) :
    (dualCopAntipode k H φ).ofConv (x * y) • (v ⊗ₜ[k] w) =
      TensorProduct.map (dualContract k H V (x ⊗ₜ[k] v))
        (dualContract k H W (y ⊗ₜ[k] w)) (dualCopComul k H φ) := by
  obtain ⟨p, rfl⟩ := (finite_antipode_bijective k H).2 x
  obtain ⟨q, rfl⟩ := (finite_antipode_bijective k H).2 y
  rw [← antipode_mul_antidistrib, dualCopAntipode_apply_antipode, ← dualCopComul_apply k H φ p q]
  generalize dualCopComul k H φ = t
  induction t with
  | tmul a b =>
    rw [dualPair_tmul, TensorProduct.map_tmul, dualContract_tmul, dualContract_tmul,
      dualCopAntipode_apply_antipode, dualCopAntipode_apply_antipode,
      TensorProduct.tmul_smul, mul_comm (a.ofConv p), mul_smul,
      TensorProduct.smul_tmul' (a.ofConv p)]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_smul, ha, hb]

end

/-- Evaluating the tensor half-braiding on the regular generator. -/
theorem coaction_tensor (Z W : Center (FiniteModuleRep k H)) (z : Z.1.V) (w : W.1.V) :
    coaction k H (Z ⊗ W) (z ⊗ₜ[k] w) =
      TensorProduct.assoc k H Z.1.V W.1.V
        (((Z.2.β (regular k H)).hom.hom.hom.rTensor W.1.V)
          ((TensorProduct.assoc k Z.1.V H W.1.V).symm
            (z ⊗ₜ[k] coaction k H W w))) := rfl

/-- On a tensor of central representations, the dual generator acts via
the coproduct of `H*ᶜᵒᵖ`. -/
theorem dualOperator_tensor (Z W : Center (FiniteModuleRep k H)) (φ : D)
    (z : Z.1.V) (w : W.1.V) :
    dualOperator k H (Z ⊗ W) φ (z ⊗ₜ[k] w) =
      TensorProduct.map ((dualOperatorLinear k H Z).flip z) ((dualOperatorLinear k H W).flip w)
        (dualCopComul k H φ) := by
  change contract k H (Z.1.V ⊗[k] W.1.V) (dualCopAntipode k H φ).ofConv
      (coaction k H (Z ⊗ W) (z ⊗ₜ[k] w)) =
    TensorProduct.map (dualContract k H Z.1.V (coaction k H Z z))
      (dualContract k H W.1.V (coaction k H W w)) (dualCopComul k H φ)
  rw [coaction_tensor]
  generalize coaction k H W w = t
  induction t with
  | add a b ha hb =>
    simp only [TensorProduct.tmul_add, map_add, TensorProduct.map_add_right,
      LinearMap.add_apply, ha, hb]
  | tmul b w =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, beta_regular_apply]
    generalize coaction k H Z z = s
    induction s with
    | add a b ha hb =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.map_add_left,
        LinearMap.add_apply, ha, hb]
    | tmul a z =>
      rw [TensorProduct.map_tmul, TensorProduct.assoc_tmul, contract_tmul]
      exact dualContract_mul k H _ _ a b z w φ

/-- On the central tensor unit, the dual generator acts by evaluation at one. -/
theorem dualOperator_unit (φ : D) :
    dualOperator k H (𝟙_ (Center (FiniteModuleRep k H))) φ (1 : k) = φ.ofConv 1 := by
  change contract k H k (dualCopAntipode k H φ).ofConv
    ((TensorProduct.rid k H).symm (TensorProduct.lid k H ((1 : k) ⊗ₜ[k] (1 : H)))) = _
  rw [TensorProduct.lid_tmul, one_smul, TensorProduct.rid_symm_apply, contract_tmul,
    smul_eq_mul, mul_one]
  simpa only [antipode_one] using dualCopAntipode_apply_antipode k H φ 1

end CatLib.QuantumDouble
