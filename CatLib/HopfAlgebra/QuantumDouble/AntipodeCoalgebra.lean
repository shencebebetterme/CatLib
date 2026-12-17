/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:22:05 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.CanonicalAntipodes
public import CatLib.HopfAlgebra.FiniteDualCoalgebra

/-! # The coopposite dual coalgebra in the quantum double

The coopposite of the dual of a finite-dimensional algebra is the finite
dual of the opposite algebra. Transporting the coalgebra of §1.12 gives
both counit laws and coassociativity, while calculation on a pair of
vectors identifies the transported coproduct with `dualCopComul`.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module Coalgebra WithConv MulOpposite
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "E" => (finiteDual k Hᵐᵒᵖ : Type _)

/-- A functional belongs to the finite dual of the opposite algebra since
the zero ideal already has finite codimension. -/
def dualCopEquiv : D ≃ₗ[k] E where
  toFun φ := ⟨φ.ofConv ∘ₗ (opLinearEquiv k).symm.toLinearMap, by
    let : FiniteDimensional k Hᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv k (M := H))
    refine ⟨⊥, Submodule.CoFG.of_finite, fun a ha => ?_⟩
    change a = 0 at ha
    rw [ha, map_zero]⟩
  invFun f := toConv (f.val ∘ₗ (opLinearEquiv k).toLinearMap)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Choose the reversed coproduct on the convolution dual. This structure
is kept local so that the ordinary dual can use the same underlying type. -/
@[instance_reducible] def dualCopCoalgebra : Coalgebra k D :=
  (dualCopEquiv k H).coalgebra k

attribute [local instance] dualCopCoalgebra

@[simp] theorem dualCop_counit (φ : D) : counit (R := k) φ = φ.ofConv 1 := rfl

/-- The transported coproduct pairs with `x ⊗ y` as evaluation at `y * x`. -/
theorem dualCop_comul (φ : D) : comul (R := k) φ = dualCopComul k H φ := by
  apply (dualPair k H).injective
  refine TensorProduct.ext' fun x y => ?_
  rw [dualCopComul_apply]
  let e := dualCopEquiv k H
  have pairing (s : E ⊗[k] E) :
      dualPair k H (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap s)
          (x ⊗ₜ[k] y) =
        FiniteDual.pair (V := E) (W := E) (FiniteDual.ev k Hᵐᵒᵖ (op x))
          (FiniteDual.ev k Hᵐᵒᵖ (op y)) s := by
    induction s with
    | tmul a b => rw [TensorProduct.map_tmul, dualPair_tmul, FiniteDual.pair_tmul]; rfl
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  exact (pairing (FiniteDual.comul k Hᵐᵒᵖ (e φ))).trans
    (FiniteDual.comul_eval k Hᵐᵒᵖ (e φ) (op x) (op y))

/-- The pairing of a product is the tensor product of the two convolution
pairings. The indices come from arbitrary finite expressions for the two
coproducts. -/
theorem dualPair_mul (s t : D ⊗[k] D) (x y : H) :
    dualPair k H (s * t) (x ⊗ₜ[k] y) =
      ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k y).index,
        dualPair k H s ((ℛ k x).left i ⊗ₜ[k] (ℛ k y).left j) *
          dualPair k H t ((ℛ k x).right i ⊗ₜ[k] (ℛ k y).right j) := by
  induction s with
  | add a b ha hb =>
    have h : (a + b) * t = a * t + b * t := map_add (LinearMap.mulRight k t) a b
    rw [h]
    simp only [add_mul, map_add, LinearMap.add_apply, Finset.sum_add_distrib, ha, hb]
  | tmul a b =>
    induction t with
    | add c d hc hd =>
      have h : (a ⊗ₜ[k] b) * (c + d) = (a ⊗ₜ[k] b) * c + (a ⊗ₜ[k] b) * d :=
        map_add (LinearMap.mulLeft k (a ⊗ₜ[k] b)) c d
      rw [h]
      simp only [mul_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib, hc, hd]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, dualPair_tmul, (ℛ k x).convMul_apply,
        (ℛ k y).convMul_apply]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, dualPair_tmul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

/-- The reversed coproduct is still multiplicative, since `Δ(yx) = Δ(y)Δ(x)`. -/
theorem dualCopComul_mul (φ ψ : D) :
    dualCopComul k H (φ * ψ) = dualCopComul k H φ * dualCopComul k H ψ := by
  apply (dualPair k H).injective
  refine TensorProduct.ext' fun x y => ?_
  rw [dualCopComul_apply, LinearMap.convMul_apply, Bialgebra.comul_mul,
    ← (ℛ k y).eq, ← (ℛ k x).eq, dualPair_mul]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
    TensorProduct.map_tmul, LinearMap.mul'_apply, dualCopComul_apply]

/-- The coopposite of the dual bialgebra, using the original convolution
multiplication. The two underlying universes may be independent. -/
@[instance_reducible] def dualCopBialgebra : Bialgebra k D := by
  refine Bialgebra.mk' k D ?_ ?_ ?_ ?_
  · rw [dualCop_counit, LinearMap.convOne_apply, Bialgebra.counit_one, map_one]
  · intro a b
    rw [dualCop_counit, dualCop_counit, dualCop_counit, LinearMap.convMul_apply,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
  · rw [dualCop_comul]
    apply (dualPair k H).injective
    refine TensorProduct.ext' fun x y => ?_
    rw [dualCopComul_apply, Algebra.TensorProduct.one_def, dualPair_tmul]
    simp only [LinearMap.convOne_apply, Bialgebra.counit_mul, Algebra.algebraMap_self_apply,
      mul_comm]
  · intro a b
    rw [dualCop_comul, dualCop_comul, dualCop_comul, dualCopComul_mul]

/-- The Hopf algebra `H*ᶜᵒᵖ`. Its antipode is the transpose of `S⁻¹`. -/
@[instance_reducible] def dualCopHopfAlgebra : HopfAlgebra k D where
  toBialgebra := dualCopBialgebra k H
  antipode := (dualCopAntipode k H).toLinearMap
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun φ => ?_
    change LinearMap.mul' k D ((dualCopAntipode k H).toLinearMap.rTensor D
      (comul (R := k) φ)) = algebraMap k D (φ.ofConv 1)
    rw [dualCop_comul, Algebra.algebraMap_eq_smul_one]
    exact (dualCopAntipode_laws k H φ).1
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun φ => ?_
    change LinearMap.mul' k D ((dualCopAntipode k H).toLinearMap.lTensor D
      (comul (R := k) φ)) = algebraMap k D (φ.ofConv 1)
    rw [dualCop_comul, Algebra.algebraMap_eq_smul_one]
    exact (dualCopAntipode_laws k H φ).2

end CatLib.QuantumDouble
