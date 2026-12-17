/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:37:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LowestString

/-! # Detecting the leading term of a quantum reflection

For a vector of degree `a`, put `m = a i`. Consider the sum of
`(-qᵢ⁻¹)^t Fᵢ⁽ᵐ⁺ᵗ⁾ Eᵢ⁽ᵗ⁾` with negative orders interpreted as zero.
If the maximal nonzero raising order is `r`, applying
`Eᵢ⁽ᵐ⁺²ʳ⁾ Fᵢ⁽ʳ⁾` to this sum recovers the top vector up to an explicit
unit. This works at all specializations, including on nonsplit strings.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k]

/-- Pascal recursion under a sum with arbitrary coefficients. -/
theorem sum_choose_pascal (q : kˣ) (n : ℕ) (f : ℕ → k) :
    ∑ t ∈ range (n+2), quantumChoose q (n+1) t * f t =
      ∑ t ∈ range (n+1), quantumChoose q n t *
        (weight q t * f t + weight q (t-n) * f (t+1)) := by
  rw [sum_range_succ']
  simp only [choose_step, quantumChoose_zero, one_mul, mul_add, add_mul, sum_add_distrib]
  rw [add_right_comm]
  congr 1
  · let g (t : ℕ) := quantumChoose q n t * (weight q t * f t)
    have e := sum_range_succ' g (n+1)
    rw [sum_range_succ] at e
    simp only [g, quantumChoose_eq_zero q (Nat.lt_succ_self n), zero_mul, add_zero,
      quantumChoose_zero, Nat.cast_zero, weight_zero, one_mul, Nat.cast_succ] at e
    simpa only [mul_comm, mul_assoc, mul_left_comm] using e.symm
  · exact sum_congr rfl fun t _ => by ring

/-- Alternating Gaussian convolution evaluated by one Pascal step per order. -/
theorem weyl_convolution (q : kˣ) (M r : ℕ) :
    ∑ t ∈ range (r+1), quantumChoose q r t *
      ((-weight q (-1))^t * quantumChoose q (M+t) r) = (-weight q (-1-M))^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_choose_pascal, pow_succ' (-weight q (-1-M)), ← ih, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have e : weight q ((t : ℤ)-r) * weight q (-1) * weight q (r+1) = weight q t := by
      rw [← weight_add, ← weight_add, show (t : ℤ)-r + -1 + (r+1) = t by omega]
    have e' : weight q ((t : ℤ)-r) * weight q (-1) * weight q ((r : ℤ)-(M+t)) =
        weight q (-1-M) := by
      rw [← weight_add, ← weight_add, show (t : ℤ)-r + -1 + (r-(M+t)) = -1-M by omega]
    rw [← add_assoc M t 1, choose_step, Nat.cast_add, pow_succ, ← e, ← e']
    ring

namespace WeightModule.Weyl
variable {D : Datum k ι} (X : WeightModule D) (i : ι)

/-- One term of the reflection on the weight with simple coordinate `m`. -/
def term (m : ℤ) (t : ℕ) : Module.End k X.obj.V :=
  if 0 ≤ m+t then
    (-weight (D.param i) (-1))^t •
      (X.obj.ρ (dp D .neg i (m+t).toNat) * X.obj.ρ (dp D .pos i t))
  else 0

/-- The sum up to the raising order `N`, for one weight. -/
def partialSum (m : ℤ) (N : ℕ) : Module.End k X.obj.V :=
  ∑ t ∈ range (N+1), term X i m t

variable {X i} {x : X.obj.V} {a : ι → ℤ} {r : ℕ}

private theorem top_term (hx : X.IntegralWeight a x)
    (hr : ∀ u > r, X.obj.ρ (dp D .pos i u) x = 0)
    {M : ℕ} (hM : a i + r = M) {t : ℕ} (ht : t ≤ r) :
    X.obj.ρ (dp D .pos i (M+r)) (X.obj.ρ (dp D .neg i (M+t))
      (X.obj.ρ (dp D .pos i t) x)) =
      quantumChoose (D.param i) r t • X.obj.ρ (dp D .pos i r) x := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening, min_eq_right (by omega),
    map_sum, LinearMap.sum_apply, sum_eq_single_of_mem (M+t) (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self, dp_zero, one_mul, ← Module.End.mul_apply, ← map_mul, mul_assoc,
      dp_mul, show M+r-(M+t) = r-t by omega,
      Nat.sub_add_cancel ht, choose_symm _ ht, map_mul, Module.End.mul_apply,
      map_smul X.obj.ρ, LinearMap.smul_apply, map_smul,
      (hx.shift .pos i r).binomial i _ (M+t) _ (by
        simp only [Pi.add_apply, displacement, D.diag]; omega), quantumChoose_self, one_smul]
  · intro j hj hj'
    rw [mem_range] at hj
    rw [← Module.End.mul_apply, ← map_mul, mul_assoc _ (dp D .pos i (M+r-j)),
      dp_mul, map_mul, Module.End.mul_apply, map_smul X.obj.ρ, LinearMap.smul_apply,
      hr _ (by omega), smul_zero, map_zero]

private theorem detect_term (hx : X.IntegralWeight a x)
    (hr : ∀ u > r, X.obj.ρ (dp D .pos i u) x = 0)
    {M : ℕ} (hM : a i + r = M) {t : ℕ} (ht : t ≤ r) :
    X.obj.ρ (dp D .pos i (M+r)) (X.obj.ρ (dp D .neg i r) (term X i (a i) t x)) =
      (quantumChoose (D.param i) r t *
      ((-weight (D.param i) (-1))^t * quantumChoose (D.param i) (M+t) r)) •
        X.obj.ρ (dp D .pos i r) x := by
  unfold term
  split
  · rw [LinearMap.smul_apply, Module.End.mul_apply, map_smul (X.obj.ρ (dp D .neg i r)),
      ← Module.End.mul_apply (X.obj.ρ (dp D .neg i r)), ← map_mul, dp_mul,
      show r+(a i+t).toNat = M+t by omega, map_smul X.obj.ρ, LinearMap.smul_apply,
      map_smul, map_smul, top_term hx hr hM ht, smul_smul, smul_smul, ← mul_assoc,
      mul_comm _ (quantumChoose (D.param i) r t), mul_assoc]
  · rw [LinearMap.zero_apply, map_zero, map_zero, quantumChoose_eq_zero _ (by omega : M+t < r),
      mul_zero, mul_zero, zero_smul]

/-- A bound on raising orders also bounds the support of the reflection sum. -/
theorem stabilize (m : ℤ) (hr : ∀ u > r, X.obj.ρ (dp D .pos i u) x = 0)
    {N : ℕ} (hN : r ≤ N) : partialSum X i m N x = partialSum X i m r x := by
  rw [partialSum, partialSum, LinearMap.sum_apply, LinearMap.sum_apply]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hN)) fun t _ ht => ?_
  rw [mem_range] at ht
  unfold term
  split
  · rw [LinearMap.smul_apply, Module.End.mul_apply, hr t (by omega), map_zero, smul_zero]
  · rfl

/-- A divided-power test for the top nonvanishing component of the sum. -/
theorem detect (hx : X.IntegralWeight a x)
    (hr : ∀ u > r, X.obj.ρ (dp D .pos i u) x = 0)
    {M : ℕ} (hM : a i + r = M) {N : ℕ} (hN : r ≤ N) :
    X.obj.ρ (dp D .pos i (M+r)) (X.obj.ρ (dp D .neg i r) (partialSum X i (a i) N x)) =
      (-weight (D.param i) (-1-M))^r • X.obj.ρ (dp D .pos i r) x := by
  rw [stabilize _ hr hN, partialSum, LinearMap.sum_apply, map_sum, map_sum,
    ← weyl_convolution, sum_smul]
  exact sum_congr rfl fun t ht => detect_term hx hr hM (Nat.le_of_lt_succ (mem_range.mp ht))

/-- No nonzero vector carrying its integral character is killed by the sum. -/
theorem partialSum_ne_zero (hx : X.IntegralWeight a x) (hne : x ≠ 0)
    {N : ℕ} (hN : ∀ u > N, X.obj.ρ (dp D .pos i u) x = 0) :
    partialSum X i (a i) N x ≠ 0 := by
  obtain ⟨r,hr,hr'⟩ := max_order i .pos (X := X) hne
  have h := detect hx hr' (Int.toNat_of_nonneg (hx.depth_bound hne hr')).symm
    (le_of_not_gt (fun e => hr (hN r e)))
  intro he
  rw [he, map_zero, map_zero] at h
  exact smul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) hr h.symm

end WeightModule.Weyl
end CatLib.QuantumGroup.Lusztig
