/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:19:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorIntegralTerms

/-! # Specializing and summing simple-root identities

We specialize the identity in each total degree, before truncating the
series. A zero of its coefficient forces the entire tail to vanish.
Summation over the remaining degrees then gives an equality in the
specialized tensor algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open WeightModule.RootSeries TensorProduct Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- Change from total degree and toral degree to the rectangular set of
indices of a product of two finite sums. -/
theorem sum_by_degree {A : Type*} [AddCommMonoid A] (m a : ℕ) (f : ℕ → ℕ → A)
    (hf : ∀ r j, m ≤ j → f r j = 0) :
    (∑ l ∈ range (m+a), ∑ r ∈ range (min a l + 1), f r (l-r)) =
      ∑ r ∈ range (a+1), ∑ j ∈ range m, f r j := by
  have step (l : ℕ) : (∑ r ∈ range (min a l + 1), f r (l-r)) =
      ∑ r ∈ range (a+1), if r ≤ l then f r (l-r) else 0 := by
    rw [← sum_filter]
    have e : (range (a+1)).filter (· ≤ l) = range (min a l + 1) := by
      ext r
      simp only [mem_filter, mem_range]
      omega
    rw [e]
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.mp hr
  rw [show m+a = r + (m+a-r) by omega, sum_range_add]
  have hz : (∑ l ∈ range r, if r ≤ l then f r (l-r) else 0) = 0 :=
    sum_eq_zero fun l hl => ite_eq_right (not_le_of_gt (mem_range.mp hl))
  rw [hz, zero_add]
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  exact (sum_subset (range_mono (show m ≤ m+a-r by omega)) (fun j _ hj =>
    hf r j (not_lt.mp (mt mem_range.mpr hj)))).symm

variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)

theorem coefficient_eq_zero_of_le {m n : ℕ} (hm : coefficient D i m = 0) (hn : m ≤ n) :
    coefficient D i n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => rw [coefficient_succ, ih, zero_mul, zero_mul, zero_mul]

theorem term_eq_zero_of_le {m n : ℕ} (hm : coefficient D i m = 0) (hn : m ≤ n) :
    term D i n = 0 := by
  rw [term, coefficient_eq_zero_of_le D i hm hn, zero_smul]

variable [CharZero k]

/-- Transport a coefficient identity from the generic tensor square. The
two Laurent lifts need only agree after passing to the fraction field. -/
theorem specialize_degree (s : Half) (a l : ℕ)
    (h : ∑ r ∈ range (min a l + 1), genericTerm D i (l-r) * genericDelta D i s r (a-r) =
      ∑ r ∈ range (min a l + 1), genericTwist D i s r (a-r) * genericTerm D i (l-r)) :
    ∑ r ∈ range (min a l + 1), term D i (l-r) * deltaTerm D i s r (a-r) =
      ∑ r ∈ range (min a l + 1), twistTerm D i s r (a-r) * term D i (l-r) := by
  have e : tensorMap D
        (∑ r ∈ range (min a l + 1), integralTerm D i (l-r) * integralDelta D i s r (a-r)) =
      tensorMap D
        (∑ r ∈ range (min a l + 1), integralTwist D i s r (a-r) * integralTerm D i (l-r)) := by
    simp only [map_sum, map_mul, tensorMap_term, tensorMap_delta, tensorMap_twist]
    exact h
  simpa only [map_sum, map_mul, specialize_term, specialize_delta, specialize_twist] using
    specializeTensor_eq D e

/-- At any zero of the coefficient, the specialized series is a finite sum. -/
theorem partialSum_of_degrees (m : ℕ) (hm : coefficient D i m = 0) (s : Half) (a : ℕ)
    (h : ∀ l, ∑ r ∈ range (min a l + 1), term D i (l-r) * deltaTerm D i s r (a-r) =
      ∑ r ∈ range (min a l + 1), twistTerm D i s r (a-r) * term D i (l-r)) :
    partialSum D i m * specializedCoproduct D (dp D s i a) =
      twisted D s i a * partialSum D i m := by
  rw [coproduct_eq_sum, twisted, partialSum, mul_sum, sum_mul]
  simp only [sum_mul, mul_sum]
  rw [← sum_by_degree m a (fun r j => term D i j * deltaTerm D i s r (a-r))
      (fun r j hj => by rw [term_eq_zero_of_le D i hm hj, zero_mul]),
    ← sum_by_degree m a (fun r j => twistTerm D i s r (a-r) * term D i j)
      (fun r j hj => by rw [term_eq_zero_of_le D i hm hj, mul_zero])]
  exact sum_congr rfl fun l _ => h l

end CatLib.QuantumGroup.Lusztig.RootFactor
