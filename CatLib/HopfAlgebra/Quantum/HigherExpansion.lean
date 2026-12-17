/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:50:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HigherAdjoint
public import CatLib.HopfAlgebra.Quantum.ReverseAdjoint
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

/-- All integral zeros of the Gaussian product that occur on reversal. -/
theorem choose_alternating_inner (q : kˣ) (n j : ℕ) (hj : j < n) :
    ∑ b ∈ range (n+1), quantumChoose q n b * (-weight q (1-n+2*j))^b = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_choose_pascal]
    let v := -weight q (1-((n+1 : ℕ) : ℤ)+2*j)
    calc
      _ = (∑ b ∈ range (n+1), quantumChoose q n b * (-weight q (1-n+2*j))^b) *
          (1-weight q (2*(j-(n : ℤ)))) := by
        rw [sum_mul]
        refine sum_congr rfl fun t _ => ?_
        have e : weight q t * v^t = (-weight q (1-n+2*j))^t := by
          have hp : weight q (1 : ℤ) ^ t = weight q t := by simp [weight_eq]
          unfold v
          rw [← hp, ← mul_pow, mul_neg, ← weight_add,
            show (1 : ℤ)+(1-((n+1 : ℕ) : ℤ)+2*j) = 1-n+2*j by omega]
        have h : weight q ((t : ℤ)-n) * v = -(weight q t * weight q (2*(j-(n : ℤ)))) := by
          unfold v
          rw [mul_neg, ← weight_add, ← weight_add,
            show (t : ℤ)-n+(1-((n+1 : ℕ) : ℤ)+2*j) = t+2*(j-(n : ℤ)) by omega]
        change quantumChoose q n t * (weight q t * v^t + weight q (t-n) * v^(t+1)) = _
        rw [← e, pow_succ', ← mul_assoc (weight q ((t : ℤ)-n)), h]
        ring
      _ = _ := by
        by_cases hn : j < n
        · rw [ih hn, zero_mul]
        · simp [show j = n by omega]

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

/-- Move a divided power across `f` from the other side. -/
theorem reverseAdjoint_expansion (t : ℕ) :
    f * dp D s i t =
      ∑ r ∈ range (t+1), weight q ((z : ℤ)-r) ^ (t-r) •
        (dp D s i (t-r) * reverseAdjoint D s i z f r) := by
  let v (a : ℕ) := weight q ((z : ℤ)-a) ^ (t-a) • (dp D s i (t-a) * (f * dp D s i a))
  let g (a b : ℕ) := (quantumChoose q (t-a) b * (-weight q (1-((t-a : ℕ) : ℤ)))^b) • v a
  symm
  calc
    _ = ∑ a ∈ range (t+1), ∑ b ∈ range (t-a+1), g a b := by
      simp only [reverseAdjoint, mul_sum, smul_sum]
      refine triangle _ _ _ fun a b h => ?_
      unfold g v
      rw [Nat.add_sub_cancel, mul_smul_comm, mul_assoc (dp D s i b),
        ← mul_assoc _ (dp D s i b), dp_mul,
        show t-(a+b)+b = t-a by omega, ← choose_symm q (show t-(a+b) ≤ t-a by omega),
        show t-a-(t-(a+b)) = b by omega, smul_mul_assoc, smul_smul, smul_smul, smul_smul,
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

/-- A Serre bound for the divided adjoints implies the same bound after
reversal. The proof works in the specialized algebra itself. -/
theorem reverseAdjoint_vanish (h : ∀ j > z, higherAdjoint D s i z f j = 0)
    (r : ℕ) (hr : z < r) : reverseAdjoint D s i z f r = 0 := by
  let v := -weight q ((z : ℤ)-r+1)
  let w (j : ℕ) := -weight q (1-((r-j : ℕ) : ℤ)+2*((z : ℤ)-j))
  let g (j b : ℕ) := (quantumChoose q (r-j) b * w j ^ b) •
    v^j • (higherAdjoint D s i z f j * dp D s i (r-j))
  calc
    _ = ∑ j ∈ range (r+1), ∑ b ∈ range (r-j+1), g j b := by
      unfold reverseAdjoint
      simp_rw [higherAdjoint_expansion D s i z f, sum_mul, smul_sum]
      refine Eq.trans (sum_congr rfl fun t _ => (sum_range_reflect _ (t+1)).symm)
        (triangle _ _ _ ?_)
      intro j b hb
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      unfold g
      have e : v * weight q ((z : ℤ)-j) = w j := by
        unfold v w
        rw [neg_mul, ← weight_add,
          show (z : ℤ)-r+1+(z-j) = 1-((r-j : ℕ) : ℤ)+2*(z-j) by omega]
      rw [smul_mul_assoc, mul_assoc _ (dp D s i b), dp_mul,
        show b+(r-(j+b)) = r-j by omega, mul_smul_comm, smul_smul, smul_smul, smul_smul,
        ← e, mul_pow, pow_add]
      unfold v
      congr 1
      ring
    _ = 0 := by
      refine sum_eq_zero fun j hj => ?_
      unfold g w
      rw [← sum_smul]
      by_cases he : z < j
      · rw [h j he, zero_mul, smul_zero, smul_zero]
      · rw [← Nat.cast_sub (by omega : j ≤ z), choose_alternating_inner _ _ _ (by omega),
          zero_smul]

end CatLib.QuantumGroup.Lusztig
