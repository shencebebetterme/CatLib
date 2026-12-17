/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:13:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorAlgebra
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningTorus

/-! # Intertwining the raising generator of a simple root

Commuting the raising generator through one term of the series gives the
next term of the commutator. The resulting identity in the tensor square
involves no division by a quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open WeightModule.RootSeries TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "S" => Specialized D
local notation "Kp" => specialize D (torus D i)
local notation "Km" => specialize D (torusInv D i)
local notation "E₁" => dp D Half.pos i 1

private theorem lowering_torus (n : ℕ) :
    dp D .neg i n * Kp - Km * dp D .neg i n =
      ((D.param i : k)^n * ((D.param i : k) - (D.param i : k)⁻¹)) •
        (dp D .neg i n * factor D i (-n)) := by
  have h : (D.param i : k) ^ n = weight (D.param i) n := by rw [weight_eq, zpow_natCast]
  have hq : (D.param i : k) - (D.param i : k)⁻¹ ≠ 0 := sub_ne_zero.mpr (D.admissible i)
  rw [factor, mul_smul_comm, smul_smul, Datum.coeff, mul_assoc,
    mul_inv_cancel₀ hq, mul_one, h,
    mul_sub, smul_sub, mul_smul_comm, mul_smul_comm, smul_smul, ← weight_add,
    add_neg_cancel, weight_zero, one_smul, dp_torusInv, smul_smul, smul_smul,
    ← weight_add, ← weight_add, show (n : ℤ) + - -(n : ℤ) +
      displacement D .neg i n i = 0 by simp [displacement, D.diag, mul_two],
    weight_zero, one_smul]

theorem raising_step (n : ℕ) :
    term D i n * (E₁ ⊗ₜ[k] Kp) - (E₁ ⊗ₜ[k] Km) * term D i n =
      ((1 : S) ⊗ₜ[k] E₁) * term D i (n+1) - term D i (n+1) * ((1 : S) ⊗ₜ[k] E₁) := by
  simp only [term, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, dp_one_mul D i .pos, dp_mul_one D i .pos, ← smul_sub, ← TensorProduct.tmul_sub]
  rw [dp_pos_one_mul_neg, add_sub_cancel_left, lowering_torus, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, smul_smul, coefficient_succ]
  simp only [mul_assoc]

/-- The truncated factor intertwines the two raising coproducts with
opposite torus powers, at every zero of the series coefficient. -/
theorem partialSum_raising (m : ℕ) (hm : coefficient D i m = 0) :
    partialSum D i m * (E₁ ⊗ₜ[k] Kp + (1 : S) ⊗ₜ[k] E₁) =
      (E₁ ⊗ₜ[k] Km + (1 : S) ⊗ₜ[k] E₁) * partialSum D i m :=
  telescope D i _ _ _ (raising_step D i) m hm

end CatLib.QuantumGroup.Lusztig.RootFactor
