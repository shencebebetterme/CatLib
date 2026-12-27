/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:22:05 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.CanonicalAntipodes
public import CatLib.HopfAlgebra.FiniteDualCoalgebra

/-! # The coopposite dual coalgebra in the quantum double

We use the coopposite of the finite Hopf dual on the convolution carrier.
Evaluation at `y * x` identifies this coproduct with the one transported
from the finite dual of the opposite algebra.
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
  inferInstanceAs (Coalgebra k (Coopposite (Hopf.Dual k H)))

attribute [local instance] dualCopCoalgebra

@[simp] theorem dualCop_counit (φ : D) : counit (R := k) φ = φ.ofConv 1 := rfl

/-- The transported coproduct pairs with `x ⊗ y` as evaluation at `y * x`. -/
theorem dualCop_comul (φ : D) : comul (R := k) φ = dualCopComul k H φ := rfl

/-- The same coproduct transported from the finite dual of the opposite algebra. -/
theorem dualCopEquiv_comul (φ : D) :
    TensorProduct.map (dualCopEquiv k H).symm.toLinearMap (dualCopEquiv k H).symm.toLinearMap
      (FiniteDual.comul k Hᵐᵒᵖ (dualCopEquiv k H φ)) = dualCopComul k H φ := by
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
  exact Hopf.Dual.dualDistrib_mul k H s t _ _ _ (ℛ k x).eq.symm _ _ _ (ℛ k y).eq.symm

/-- The coopposite of the dual bialgebra, on the original convolution ring. -/
@[instance_reducible] def dualCopBialgebra : Bialgebra k D :=
  inferInstanceAs (Bialgebra k (Coopposite (Hopf.Dual k H)))

theorem dualCopComul_mul (φ ψ : D) :
    dualCopComul k H (φ * ψ) = dualCopComul k H φ * dualCopComul k H ψ :=
  Bialgebra.comul_mul (R := k) (Coopposite.of (show Hopf.Dual k H from φ))
    (Coopposite.of (show Hopf.Dual k H from ψ))

/-- The Hopf algebra `H*ᶜᵒᵖ`. Its antipode is the transpose of `S⁻¹`. -/
@[instance_reducible] def dualCopHopfAlgebra : HopfAlgebra k D := by
  letI := Coopposite.hopfAlgebra (finite_antipode_bijective k (Hopf.Dual k H))
  exact inferInstanceAs (HopfAlgebra k (Coopposite (Hopf.Dual k H)))

end CatLib.QuantumDouble
