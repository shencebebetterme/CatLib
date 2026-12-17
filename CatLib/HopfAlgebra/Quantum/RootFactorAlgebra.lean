/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:13:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SimpleRootFactor
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningIntegral

/-! # The simple-root factor in the specialized tensor algebra

At a root of unity the coefficient of the first excluded divided power
vanishes. A commutator recurrence then telescopes to an exact identity
for the truncated element of the tensor square.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open WeightModule.RootSeries TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "S" => Specialized D

/-- One term of the unipotent factor. -/
def term (n : ℕ) : S ⊗[k] S :=
  coefficient D i n • (dp D .pos i n ⊗ₜ[k] dp D .neg i n)

/-- Sum over divided powers of orders strictly below `m`. -/
def partialSum (m : ℕ) : S ⊗[k] S := ∑ n ∈ Finset.range m, term D i n

@[simp] theorem term_zero : term D i 0 = 1 := by
  rw [term, coefficient_zero, one_smul, dp_zero, dp_zero]
  rfl

theorem coefficient_succ (n : ℕ) :
    coefficient D i (n+1) = coefficient D i n * quantumInteger k (D.param i) (n+1 : ℕ) *
      (D.param i : k)^n * ((D.param i : k) - (D.param i : k)⁻¹) := by
  have h : (n+1) * (n+1-1) / 2 = n * (n-1) / 2 + n := by
    have : (n+1) * (n+1-1) = n * (n-1) + 2*n := by
      cases n with
      | zero => rfl
      | succ n => simp only [Nat.add_sub_cancel]; ring
    omega
  rw [coefficient, coefficient, h, pow_add, pow_succ, quantumFactorial_succ]
  ring

theorem dp_one_mul (s : Half) (n : ℕ) :
    dp D s i 1 * dp D s i n = quantumInteger k (D.param i) (n+1 : ℕ) • dp D s i (n+1) := by
  rw [dp_mul, add_comm 1 n, choose_one]

theorem dp_mul_one (s : Half) (n : ℕ) :
    dp D s i n * dp D s i 1 = quantumInteger k (D.param i) (n+1 : ℕ) • dp D s i (n+1) := by
  rw [← dp_one_mul, dp, dp, ← map_mul, ← map_mul]
  apply congrArg (specialize D)
  apply Subtype.ext
  change divided D s i n * divided D s i 1 = divided D s i 1 * divided D s i n
  rw [divided_one, divided, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']

/-- Sum the commutator recurrence, including the boundary at order zero. -/
theorem telescope (A B L : S ⊗[k] S)
    (step : ∀ n, term D i n * A - B * term D i n =
      L * term D i (n+1) - term D i (n+1) * L)
    (m : ℕ) (hm : coefficient D i m = 0) :
    partialSum D i m * (A + L) = (B + L) * partialSum D i m := by
  have h (n : ℕ) : partialSum D i n * A - B * partialSum D i n =
      L * partialSum D i (n+1) - partialSum D i (n+1) * L := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      have e (j : ℕ) : partialSum D i (j+1) = partialSum D i j + term D i j :=
        Finset.sum_range_succ _ _
      rw [e (n+1), mul_add, add_mul, e n, add_mul, mul_add]
      rw [e n] at ih
      linear_combination (norm := abel) ih + step n
  have e := h m
  have z : partialSum D i (m+1) = partialSum D i m := by
    rw [partialSum, Finset.sum_range_succ, term, hm, zero_smul, add_zero]
    rfl
  rw [z] at e
  rw [mul_add, add_mul]
  linear_combination (norm := abel) e

end CatLib.QuantumGroup.Lusztig.RootFactor
