/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:12:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylOpposition
public import CatLib.HopfAlgebra.Quantum.RootFactorIntegralTerms

/-! # Intertwining by the ordered product at an opposite node

The tensor identity for a word and for one reflection compares
the ordered product with a single root factor. The twisted coproduct
then transports term by term, including the divided powers whose
quantum factorial is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl.Opposes
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι} {l : List ι} {j i : ι}
  {X Y : WeightModule D} (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "V" => X.obj.V ⊗[k] Y.obj.V

def tensorTransfer (l : List ι) (j : ι) : V ≃ₗ[k] V :=
  TensorProduct.congr (transfer X hX l j) (transfer Y hY l j)

local notation "U" => tensorTransfer hX hY l j
local notation "A" => X.obj.tensorAction Y.obj

theorem twisted (h : Opposes D l j i) (s : Half) (n : ℕ) (v : V) :
    U (A (RootFactor.twisted D s j n) v) = A (RootFactor.twisted D s i n) (U v) := by
  rw [RootFactor.twisted, RootFactor.twisted, map_sum, map_sum,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    cases s <;>
      simp only [RootFactor.twistTerm, h.param, map_smul, LinearMap.smul_apply,
        FiniteModuleRep.tensorAction_tmul, TensorProduct.map_tmul, map_mul, End.mul_apply,
        tensorTransfer, TensorProduct.congr_tmul, h.transfer_dp, h.torus_pow, h.torusInv_pow]

variable [CharZero k]

theorem compare (v : V) :
    factors X Y hX hY l (transfer (X.tensor Y) (hX.tensor hY) l j v) =
      U (X.simpleRootFactor Y j v) := by
  obtain ⟨w,rfl⟩ := (equiv (X.tensor Y) j (hX.tensor hY)).surjective v
  rw [transfer, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, factors_word,
    equiv_apply, coboundary j hX hY]
  induction w using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    rw [tensorWord, TensorProduct.congr_tmul, tensorTransfer, TensorProduct.map_tmul,
      TensorProduct.congr_tmul, transfer, transfer, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, ← equiv_apply j hX, ← equiv_apply j hY,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Intertwining for the complete ordered product reduces to the
simple-root identity at the source node. -/
theorem factors_dp (h : Opposes D l j i) (s : Half) (n : ℕ)
    (hs : ∀ z, X.simpleRootFactor Y j ((X.tensor Y).obj.ρ (dp D s j n) z) =
      A (RootFactor.twisted D s j n) (X.simpleRootFactor Y j z)) (v : V) :
    factors X Y hX hY l ((X.tensor Y).obj.ρ (dp D s i n) v) =
      A (RootFactor.twisted D s i n) (factors X Y hX hY l v) := by
  obtain ⟨w,rfl⟩ := (transfer (X.tensor Y) (hX.tensor hY) l j).surjective v
  rw [← h.transfer_dp, compare, compare, hs, h.twisted]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl.Opposes
