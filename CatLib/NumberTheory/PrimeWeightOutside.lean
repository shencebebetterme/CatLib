/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:25:33 +08:00
-/
module

public import CatLib.FusionRing.Grading.PrimePower

/-! # Finding a term outside a prescribed part of a vanishing sum -/

@[expose] public section

namespace CatLib
open scoped Classical

/-- If the sum over a distinguished set is an integer prime to `p`,
some nonzero term outside that set has a weight prime to `p`. -/
theorem exists_prime_to_weight_outside {ι k : Type*} [Fintype ι] [Field k] [CharZero k]
    {p n : ℕ} (hp : p ≠ 0) (hn : ¬ p ∣ n) (s : Finset ι) (d : ι → ℕ) (x : ι → k)
    (alg : ∀ i, IsIntegral ℤ (x i)) (mass : ∑ i ∈ s, (d i : k) * x i = n)
    (zero : ∑ i, (d i : k) * x i = 0) : ∃ i ∉ s, ¬ p ∣ d i ∧ x i ≠ 0 := by
  classical
  by_contra! miss
  let b := ∑ i ∈ sᶜ, ((d i / p : ℕ) : k) * x i
  have eq (i) (hi : i ∈ sᶜ) :
      (p : k) * (((d i / p : ℕ) : k) * x i) = d i * x i := by
    by_cases h : p ∣ d i
    · rw [←mul_assoc,←Nat.cast_mul,Nat.mul_div_cancel' h]
    · rw [miss i (Finset.mem_compl.mp hi) h,mul_zero,mul_zero,mul_zero]
  have pb : (n : k) + p * b = 0 := by
    dsimp only [b]
    rw [Finset.mul_sum,Finset.sum_congr rfl eq,←mass,Finset.sum_add_sum_compl,zero]
  apply hn
  apply dvd_of_integral_natCast_div (K := k) hp
  have h : (n : k) / p = -b := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hp)).mpr
    linear_combination pb
  rw [h]
  exact (IsIntegral.sum _ fun i _ => (isIntegral_natCast _).mul (alg i)).neg

end CatLib
