/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:03:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Characters
public import CatLib.HopfAlgebra.GroupLikeOrder
public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual

/-! # Characters as grouplikes of the ordinary Hopf dual -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open Module WithConv QuantumDouble
open scoped RingTheory.LinearMap TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
attribute [local instance] dualHopfAlgebra

/-- The usual coproduct on the linear dual makes this identification multiplicative. -/
def dualPoints : WithConv (H →ₐ[k] k) ≃* GroupLike k D where
  toFun f := ⟨toConv f.ofConv.toLinearMap, by
    refine ⟨map_one f.ofConv, ?_⟩
    rw [dual_comul]
    apply (dualPair k H).injective
    refine TensorProduct.ext' fun x y => ?_
    rw [dualComul_apply, dualPair_tmul]
    exact map_mul f.ofConv x y⟩
  invFun g := toConv (AlgHom.ofLinearMap g.val.ofConv g.2.counit_eq_one (fun x y => by
    have e := dualComul_apply k H g.val x y
    rw [← dual_comul, g.2.comul_eq_tmul_self, dualPair_tmul] at e
    exact e.symm))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- No splitting or characteristic restriction is needed. -/
theorem card_characters_dvd : Nat.card (WithConv (H →ₐ[k] k)) ∣ finrank k H := by
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  have dim := (WithConv.linearEquiv k (Dual k H)).finrank_eq.trans (Subspace.dual_finrank_eq ..)
  rw [Nat.card_congr (dualPoints k H).toEquiv, ← dim]
  exact card_groupLike_dvd_finrank k D

end CatLib.FiniteFunctions
