/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:02:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylTensorExpand
public import CatLib.HopfAlgebra.Quantum.RootFactorInverse

/-! # Evaluation of the two sums in a reflected tensor

Positive offsets vanish. At offset `-n` the first leg is the reflected
vector raised by order `n`. For the second leg, changing the order of
the divided powers contributes an alternating Gaussian sum. Its Pascal
recurrence gives the inverse root coefficient directly.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset TensorProduct RootSeries
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k]

private def gaussianFactor (q : kˣ) (n : ℕ) : k :=
  ∑ j ∈ range (n+1), quantumChoose q n j * (-weight q (-(n : ℤ)-1))^j

private theorem gaussianFactor_succ (q : kˣ) (n : ℕ) :
    gaussianFactor q (n+1) = gaussianFactor q n * (1-weight q (-2*(n+1))) := by
  rw [gaussianFactor, gaussianFactor, sum_choose_pascal, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  let v := -weight q (-((n+1 : ℕ) : ℤ)-1)
  have e : weight q t * v^t = (-weight q (-(n : ℤ)-1))^t := by
    have h : weight q (1 : ℤ) ^ t = weight q t := by
      simp [weight_eq]
    unfold v
    rw [← h, ← mul_pow, mul_neg, ← weight_add,
      show (1 : ℤ)+(-((n+1 : ℕ) : ℤ)-1) = -n-1 by omega]
  change quantumChoose q n t * (weight q t * v^t + weight q (t-n) * v^(t+1)) = _
  have h : weight q ((t : ℤ)-n) * v = -(weight q t * weight q (-2*(n+1))) := by
    unfold v
    rw [mul_neg, ← weight_add, ← weight_add,
      show (t : ℤ)-n + (-((n+1 : ℕ) : ℤ)-1) = t+ -2*(n+1) by omega]
  rw [← e, pow_succ', ← mul_assoc (weight q ((t : ℤ)-n)), h]
  ring

private theorem coefficient_factor (D : Datum k ι) (i : ι) (n : ℕ) :
    inverseCoefficient D i n = (-weight (D.param i) 1)^n * gaussianFactor (D.param i) n := by
  induction n with
  | zero => simp [gaussianFactor]
  | succ n ih =>
    rw [inverseCoefficient_succ, ih, gaussianFactor_succ, pow_succ]
    ring

variable {D : Datum k ι} {X Y : WeightModule D} {x : X.obj.V} {y : Y.obj.V}
variable {a b : ι → ℤ} (i : ι)
local notation "q" => (D.param i)

theorem leg_positive (hx : X.IntegralWeight a x) {u : ℤ} (hu : 0 < u) :
    leg X i (a i+u) u x = 0 := by
  have e := offset_eq (i := i) hx .pos (a i+u) u.toNat (by
    simp [Int.toNat_of_nonneg hu.le])
  rw [ite_eq_right (by omega), offset, Int.toNat_of_nonneg hu.le] at e
  exact e

private theorem ratio_shift (n : ℕ) :
    -weight q (-(n : ℤ)-1) = -weight q (-1) * weight q (-(n : ℤ)) := by
  rw [neg_mul, ← weight_add, show -(n : ℤ)-1 = -1 + -n by omega]

theorem leg_left (hx : X.IntegralWeight a x) (n : ℕ) :
    leg X i (a i-n) (-(n : ℤ)) x =
      X.obj.ρ (dp D .pos i n) (operator X i x) := by
  rw [← translated_pos i hx, translated, leg, ratio_shift]
  refine sum_congr rfl fun t _ => ?_
  have e : weight q (-(n : ℤ))^t = weight q (-(t : ℤ))^n := by
    rw [weight_eq, weight_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      show -(n : ℤ) * t = -t * (n : ℤ) by ring]
  rw [mul_pow, e]

private theorem leg_right (hx : X.IntegralWeight a x) (n : ℕ) :
    leg X i (a i+n) (-(n : ℤ)) x =
      gaussianFactor q n • translated X i .neg (a i+n) n x := by
  let d := a i+n
  let v := -weight q (-(n : ℤ)-1)
  let g (j u : ℕ) := (quantumChoose q n j * v^j) • v^u • block X i .neg d u x
  calc
    _ = ∑ t ∈ range (cap X i+n+1), v^t • block X i .pos d t x := by
      refine sum_subset (range_mono (by omega)) fun t _ ht => ?_
      rw [mem_range] at ht
      rw [block_vanish X i .pos d (by omega : cap X i < t), smul_zero]
    _ = ∑ t ∈ range (cap X i+n+1), ∑ j ∈ range (n+1),
        (if j ≤ t then g j (t-j) else 0) := by
      refine sum_congr rfl fun t _ => ?_
      rw [straighten hx .pos d n t rfl, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      split
      · unfold g
        rw [smul_smul, smul_smul, mul_assoc, ← pow_add, Nat.add_sub_cancel' ‹j ≤ t›, mul_comm]
        rfl
      · rw [smul_zero]
    _ = ∑ j ∈ range (n+1), ∑ u ∈ range (cap X i+1), g j u := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj =>
        shift_sum (cap X i) n j (Nat.le_of_lt_succ (mem_range.mp hj)) (g j) ?_
      intro u hu
      unfold g
      rw [block_vanish X i _ _ hu, smul_zero, smul_zero]
    _ = _ := by
      rw [sum_comm, translated, smul_sum]
      refine sum_congr rfl fun u _ => ?_
      unfold g v
      rw [← sum_smul, ← gaussianFactor, ratio_shift, mul_pow]
      have e : weight q (-(n : ℤ))^u = weight q (-(u : ℤ))^n := by
        rw [weight_eq, weight_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          show -(n : ℤ) * u = -u * (n : ℤ) by ring]
      rw [e]

/-- The two legs at offset `-n` give exactly the order-`n` term of the
inverse simple-root factor acting on the separate reflections. -/
theorem leg_product (hx : X.IntegralWeight a x) (hy : Y.IntegralWeight b y) (n : ℕ) :
    weight q (-(n : ℤ)*(b i- -n)) •
      (leg X i (a i+ -n) (-n) x ⊗ₜ[k] leg Y i (b i- -n) (-n) y) =
      inverseCoefficient D i n •
        (X.obj.ρ (dp D .pos i n) (operator X i x) ⊗ₜ[k]
          Y.obj.ρ (dp D .neg i n) (operator Y i y)) := by
  rw [← sub_eq_add_neg, sub_neg_eq_add, leg_left i hx, leg_right i hy, translated_neg i hy,
    tmul_smul, tmul_smul, smul_smul (gaussianFactor q n), smul_smul, coefficient_factor,
    mul_left_comm, mul_comm (gaussianFactor q n)]
  have e : weight q (-(n : ℤ)*(b i+n)) = weight q (-(b i+n)) ^ n := by
    rw [weight_eq, weight_eq, ← zpow_natCast, ← zpow_mul,
      show -(n : ℤ)*(b i+n) = -(b i+n)*n by ring]
  rw [e, ← mul_pow, mul_neg, ← weight_add,
    show -(b i+n) + (1+b i+n) = 1 by omega]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
