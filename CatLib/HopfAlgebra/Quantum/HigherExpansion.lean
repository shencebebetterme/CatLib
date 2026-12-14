module

public import CatLib.HopfAlgebra.Quantum.HigherAdjoint
public import CatLib.HopfAlgebra.Quantum.WeylSum

/-! # Inverting the higher divided adjoints

Two alternating Gaussian sums give inversion for the expansion in
higher adjoints. The formula holds for arbitrary elements of the
specialized algebra, before imposing any Serre bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k]

theorem choose_alternating (q : kˣ) (n : ℕ) (hn : 0 < n) :
    ∑ b ∈ range (n+1), quantumChoose q n b * (-weight q (n-1))^b = 0 := by
  obtain _ | n := n
  · omega
  rw [Nat.cast_succ, add_sub_cancel_right, sum_choose_pascal]
  refine sum_eq_zero fun t _ => ?_
  rw [pow_succ', ← mul_assoc (weight q ((t : ℤ)-n)), mul_neg, ← weight_add, sub_add_cancel,
    neg_mul, add_neg_cancel, mul_zero]

theorem choose_alternating_inv (q : kˣ) (n : ℕ) (hn : 0 < n) :
    ∑ b ∈ range (n+1), quantumChoose q n b * (-weight q (1-n))^b = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero n
    (neg_ne_zero.mpr (show weight q (n-1) ≠ 0 from Units.ne_zero _)))
  rw [mul_zero, ← choose_alternating q n hn, mul_sum, ← sum_range_reflect
    (fun b => quantumChoose q n b * (-weight q (n-1))^b)]
  refine sum_congr rfl fun b hb => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hb)
  rw [Nat.add_sub_cancel, choose_symm q h, mul_left_comm,
    ← pow_sub_mul_pow (-weight q (n-1)) h, mul_assoc, ← mul_pow, neg_mul_neg,
    ← weight_add, sub_add_sub_cancel, sub_self, weight_zero, one_pow, mul_one]

private theorem triangle {A : Type} [AddCommMonoid A] (t : ℕ) (f g : ℕ → ℕ → A)
    (h : ∀ a b, a+b ≤ t → f (a+b) b = g a b) :
    ∑ r ∈ range (t+1), ∑ b ∈ range (r+1), f r b =
      ∑ a ∈ range (t+1), ∑ b ∈ range (t-a+1), g a b := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1-x.2,x.2⟩) (fun x _ => ⟨x.1+x.2,x.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,j⟩ hij
    simp only [mem_sigma, mem_range] at hij
    simp only [mem_sigma, mem_range, Sigma.mk.injEq, heq_eq_eq]
  · omega
  · omega
  · simp [Nat.sub_add_cancel (show j ≤ i by omega)]
  · simp
  · simpa [Nat.sub_add_cancel (show j ≤ i by omega)] using h (i-j) j (by omega)

private theorem weight_power (q : kˣ) (z : ℤ) (r : ℕ) :
    weight q z ^ r = weight q (z*r) := by
  rw [weight_eq, weight_eq, zpow_mul, zpow_natCast]

private theorem coefficient_inverse (q : kˣ) (z t a b : ℕ) (h : a+b ≤ t) :
    weight q ((z : ℤ)-(a+b)) ^ (t-(a+b)) * (-weight q ((z : ℤ)-(a+b)+1)) ^ b =
      weight q ((z : ℤ)-a) ^ (t-a) * (-weight q (1-((t-a : ℕ) : ℤ))) ^ b := by
  rw [neg_pow, neg_pow (weight q (1-((t-a : ℕ) : ℤ))), mul_left_comm,
    mul_left_comm (weight q ((z : ℤ)-a) ^ _)]
  simp only [weight_power, ← weight_add, Nat.cast_sub (show a ≤ t by omega), Nat.cast_sub h,
    Nat.cast_add]
  congr 2
  ring

variable (D : Datum k ι) (s : Half) (i : ι) (z : ℕ) (f : Specialized D)
local notation "q" => (D.param i)

/-- Move a divided power across `f`, in terms of the divided adjoints of `f`. -/
theorem higherAdjoint_expansion (t : ℕ) :
    dp D s i t * f =
      ∑ r ∈ range (t+1), weight q ((z : ℤ)-r) ^ (t-r) •
        (higherAdjoint D s i z f r * dp D s i (t-r)) := by
  let v (a : ℕ) := weight q ((z : ℤ)-a) ^ (t-a) • (dp D s i a * f * dp D s i (t-a))
  let g (a b : ℕ) := (quantumChoose q (t-a) b * (-weight q (1-((t-a : ℕ) : ℤ)))^b) • v a
  symm
  calc
    _ = ∑ a ∈ range (t+1), ∑ b ∈ range (t-a+1), g a b := by
      simp only [higherAdjoint, sum_mul, smul_sum]
      refine triangle _ _ _ fun a b h => ?_
      unfold g v
      rw [Nat.add_sub_cancel, smul_mul_assoc, mul_assoc _ (dp D s i b), dp_mul,
        show b+(t-(a+b)) = t-a by omega, mul_smul_comm, smul_smul, smul_smul, smul_smul,
        Nat.cast_add, coefficient_inverse _ z t a b h]
      congr 1
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_self _))]
      · simp [g,v]
      · intro a ha hat
        rw [mem_range] at ha
        unfold g
        rw [← sum_smul, choose_alternating_inv _ _ (by omega), zero_smul]

end CatLib.QuantumGroup.Lusztig
