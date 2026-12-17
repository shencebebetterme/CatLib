/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:21:13 +08:00
-/
import CatLib.HopfAlgebra.Quantum.RootFactorIntegral

/-! # Intertwining at orders with zero quantum factorial -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig RootFactor
open scoped TensorProduct
noncomputable section
variable {k ι : Type} [Field k] [CharZero k] (D : Datum k ι) (i : ι) (m : ℕ)
  (hm : quantumFactorial (D.param i) m = 0)

include hm in
example (s : Half) (n : ℕ) :
    partialSum D i m * specializedCoproduct D (dp D s i n) =
      twisted D s i n * partialSum D i m :=
  partialSum_dp D i m (by rw [WeightModule.RootSeries.coefficient, hm, mul_zero]) s n

include hm in
example :
    partialSum D i m * specializedCoproduct D (dp D .pos i m) =
      (∑ p ∈ Finset.antidiagonal m, weight (D.param i) (-(p.1 : ℤ) * p.2) •
        (dp D .pos i p.1 ⊗ₜ[k] (dp D .pos i p.2 * specialize D (torusInv D i) ^ p.1))) *
        partialSum D i m := by
  rw [← twisted_pos, partialSum_dp D i m (by rw [WeightModule.RootSeries.coefficient, hm, mul_zero])]

include hm in
example :
    partialSum D i m * specializedCoproduct D (dp D .neg i (m+1)) =
      (∑ p ∈ Finset.antidiagonal (m+1), weight (D.param i) (-(p.1 : ℤ) * p.2) •
        ((dp D .neg i p.1 * specialize D (torus D i) ^ p.2) ⊗ₜ[k] dp D .neg i p.2)) *
        partialSum D i m := by
  rw [← twisted_neg, partialSum_dp D i m (by rw [WeightModule.RootSeries.coefficient, hm, mul_zero])]

#print axioms RootFactor.specialized_intertwining
#print axioms RootFactor.partialSum_dp
