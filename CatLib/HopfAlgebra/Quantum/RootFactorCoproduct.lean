/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:22:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorIntegralSum
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
import Mathlib.Algebra.BigOperators.Intervals

/-! # Coproduct identities for the finite simple-root factor

In the first coproduct identity the outer factor has a power of
`Kᵢ` in the middle. In the second it has the inverse power. The
Gaussian binomial from multiplication of divided powers absorbs the
two quantum factorials, including on the boundary of the truncation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open WeightModule.RootSeries TensorProduct Finset TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "S" => Specialized D
local notation "T₃" => S ⊗[k] (S ⊗[k] S)

private theorem triangle (r t : ℕ) :
    (r+t) * (r+t-1) / 2 = r * (r-1) / 2 + t * (t-1) / 2 + r*t := by
  rw [← sum_range_id, ← sum_range_id, ← sum_range_id, sum_range_add, sum_add_distrib,
    sum_const, card_range, smul_eq_mul]
  ring

/-- Quantum binomial normalization of the two-factor product. -/
theorem coefficient_add (r t : ℕ) :
    coefficient D i (r+t) * weight (D.param i) (-(r : ℤ) * t) =
      coefficient D i r * coefficient D i t * quantumChoose (D.param i) (r+t) r := by
  have hf : quantumFactorial (D.param i) (r+t) = quantumChoose (D.param i) (r+t) r *
      (quantumFactorial (D.param i) r * quantumFactorial (D.param i) t) := by
    simpa only [Nat.add_sub_cancel_left] using
      (quantumChoose_mul_factorials (D.param i) (r+t) r (Nat.le_add_right r t)).symm
  have hw : weight (D.param i) (-(r : ℤ) * t) = ((D.param i : k) ^ (r*t))⁻¹ := by
    rw [weight_eq, neg_mul, ← Nat.cast_mul, zpow_neg, zpow_natCast]
  rw [coefficient, coefficient, coefficient, hf, hw, triangle, pow_add, pow_add, pow_add]
  have hu := pow_ne_zero (r*t) (D.param i).ne_zero
  field_simp

/-- Torus contributed by the middle tensor position. -/
def middle (s : Half) : S :=
  specialize D (match s with | .pos => torus D i | .neg => torusInv D i)

/-- One term acting on positions one and three, with the torus on position two. -/
def outerTerm (s : Half) (r : ℕ) : T₃ :=
  coefficient D i r •
    (dp D .pos i r ⊗ₜ[k] ((middle D i s ^ r) ⊗ₜ[k] dp D .neg i r))

def outer (s : Half) (m : ℕ) : T₃ := ∑ r ∈ range m, outerTerm D i s r

private def splitTerm (s : Half) (r t : ℕ) : T₃ :=
  (coefficient D i (r+t) * weight (D.param i) (-(r : ℤ) * t)) •
    match s with
    | .pos => dp D .pos i r ⊗ₜ[k]
        ((specialize D (torus D i) ^ r * dp D .pos i t) ⊗ₜ[k] dp D .neg i (r+t))
    | .neg => dp D .pos i (r+t) ⊗ₜ[k]
        ((specialize D (torusInv D i) ^ r * dp D .neg i t) ⊗ₜ[k] dp D .neg i r)

private theorem split_pos (r t : ℕ) :
    splitTerm D i .pos r t = outerTerm D i .pos r * lastTwo (term D i t) := by
  have e (x y : S) : lastTwo (x ⊗ₜ[k] y) = (1 : S) ⊗ₜ[k] (x ⊗ₜ[k] y) := rfl
  rw [splitTerm, coefficient_add, outerTerm, term, map_smul, e, smul_mul_assoc,
    mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, dp_mul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul, smul_smul]
  rfl

private theorem split_neg (r t : ℕ) :
    splitTerm D i .neg r t = outerTerm D i .neg r * firstTwo (term D i t) := by
  have e (x y : S) : firstTwo (x ⊗ₜ[k] y) = x ⊗ₜ[k] (y ⊗ₜ[k] (1 : S)) := rfl
  rw [splitTerm, coefficient_add, outerTerm, term, map_smul, e, smul_mul_assoc,
    mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, dp_mul, ← TensorProduct.smul_tmul', smul_smul, smul_smul]
  rfl

private theorem split_sum (m : ℕ) (hm : coefficient D i m = 0) (s : Half) :
    (∑ n ∈ range m, ∑ r ∈ range (n+1), splitTerm D i s r (n-r)) =
      ∑ r ∈ range m, ∑ t ∈ range m, splitTerm D i s r t := by
  rw [sum_range_diag_flip]
  refine sum_congr rfl fun r _ => sum_subset (range_mono (Nat.sub_le m r)) ?_
  intro t _ ht
  rw [mem_range] at ht
  rw [splitTerm.eq_def, coefficient_eq_zero_of_le D i hm (by omega), zero_mul, zero_smul]

variable [CharZero k]

private theorem deltaFirst_term (n : ℕ) :
    deltaFirst (specializedCoproduct D) (term D i n) =
      ∑ r ∈ range (n+1), splitTerm D i .pos r (n-r) := by
  rw [term, map_smul]
  change coefficient D i n • (Algebra.TensorProduct.assoc k k k S S S)
    (specializedCoproduct D (dp D .pos i n) ⊗ₜ[k] dp D .neg i n) = _
  rw [coproduct_eq_sum, TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [deltaTerm, ← TensorProduct.smul_tmul', map_smul, Algebra.TensorProduct.assoc_tmul, smul_smul,
    splitTerm, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hr))]

private theorem deltaLast_term (n : ℕ) :
    deltaLast (specializedCoproduct D) (term D i n) =
      ∑ r ∈ range (n+1), splitTerm D i .neg r (n-r) := by
  rw [term, map_smul]
  change coefficient D i n • (dp D .pos i n ⊗ₜ[k] specializedCoproduct D (dp D .neg i n)) = _
  rw [coproduct_eq_sum, TensorProduct.tmul_sum, Finset.smul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [deltaTerm, TensorProduct.tmul_smul, smul_smul, splitTerm,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hr))]

/-- Apply the coproduct on the first position of the root factor. -/
theorem deltaFirst_partialSum (m : ℕ) (hm : coefficient D i m = 0) :
    deltaFirst (specializedCoproduct D) (partialSum D i m) =
      outer D i .pos m * lastTwo (partialSum D i m) := by
  simp only [partialSum, outer, map_sum, deltaFirst_term, split_sum D i m hm]
  rw [sum_mul]
  simp only [split_pos, mul_sum]

/-- Apply the coproduct on the second position of the root factor. -/
theorem deltaLast_partialSum (m : ℕ) (hm : coefficient D i m = 0) :
    deltaLast (specializedCoproduct D) (partialSum D i m) =
      outer D i .neg m * firstTwo (partialSum D i m) := by
  simp only [partialSum, outer, map_sum, deltaLast_term, split_sum D i m hm]
  rw [sum_mul]
  simp only [split_neg, mul_sum]

end CatLib.QuantumGroup.Lusztig.RootFactor
