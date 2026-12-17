/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:51:42 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFundamentalBasic
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring

/-! # Contiguous relations for truncated quantum factorial sums

Write `[n]` for the signed sine ratio at level `k`. The kernel has four lower
and four upper bounds. Simultaneous translation of all bounds by one changes
its sign. The balance condition makes the difference of two products of
four quantum integers a sum of products with only two variable factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

/-- Extend the sine ratio `[n]` to integer shifts, including negative indices. -/
def bracket (k : ℕ) (n : ℤ) : ℝ :=
  Real.sin (Real.pi * n / ((k : ℝ) + 2)) / Real.sin (Real.pi / ((k : ℝ) + 2))

theorem bracket_nat (k n : ℕ) : bracket k n = qNumber k n := by simp [bracket, qNumber]

@[simp] theorem bracket_zero (k : ℕ) : bracket k 0 = 0 := by simp [bracket]

theorem bracket_neg (k : ℕ) (n : ℤ) : bracket k (-n) = -bracket k n := by
  simp [bracket, neg_div]

theorem bracket_reflect (k : ℕ) (n : ℤ) : bracket k (k+2-n) = bracket k n := by
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  unfold bracket
  push_cast
  rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hk, Real.sin_pi_sub]

/-- Quantum addition `[s+t][s+r] - [t][r] = [s][s+t+r]` for signed indices. -/
theorem bracket_add (k : ℕ) (s t r : ℤ) :
    bracket k (s+t) * bracket k (s+r) =
      bracket k t * bracket k r + bracket k s * bracket k (s+t+r) := by
  have trig (x y z : ℝ) : Real.sin (x+y) * Real.sin (x+z) =
      Real.sin y * Real.sin z + Real.sin x * Real.sin (x+y+z) := by
    have h : Real.sin y = Real.sin (x+y) * Real.cos x - Real.cos (x+y) * Real.sin x := by
      rw [← Real.sin_sub, add_sub_cancel_left]
    rw [Real.sin_add x z, Real.sin_add (x+y) z, h]
    ring
  simp only [bracket, div_mul_div_comm, Int.cast_add, mul_add, add_div]
  rw [trig]
  ring

/-- The balanced four-factor identity used in the summation by parts.
The two products on the left telescope after multiplication by the kernel. -/
theorem balanced_identity (k : ℕ) (a b c d e f g h v : ℤ)
    (balance : e+f+g+h = a+b+c+d+k+2) :
    bracket k (v-a) * bracket k (v-b) * bracket k (v-c) * bracket k (v-d) +
    bracket k (e-v) * bracket k (f-v) * bracket k (g-v) * bracket k (h-v) =
    bracket k (h-a) * bracket k (h-b) * (bracket k (v-c) * bracket k (v-d)) +
    bracket k (e-c) * bracket k (f-c) * (bracket k (g-v) * bracket k (h-v)) -
    bracket k (g-d) * bracket k (g+h-a-b) * (bracket k (v-c) * bracket k (h-v)) := by
  have l := bracket_add k (v-h) (h-a) (h-b)
  rw [show v-h+(h-a) = v-a by omega, show v-h+(h-b) = v-b by omega,
    show v-a+(h-b) = v+h-a-b by omega, show v-h = -(h-v) by omega, bracket_neg] at l
  have r := bracket_add k (c-v) (e-c) (f-c)
  rw [show c-v+(e-c) = e-v by omega, show c-v+(f-c) = f-v by omega,
    show e-v+(f-c) = k+2-(g-v+(v-d)+(v+h-a-b)) by omega,
    bracket_reflect, show c-v = -(v-c) by omega, bracket_neg] at r
  have mid := bracket_add k (g-v) (v-d) (v+h-a-b)
  rw [show g-v+(v-d) = g-d by omega, show g-v+(v+h-a-b) = g+h-a-b by omega] at mid
  rw [show g-v+(v-d) = g-d by omega] at r
  rw [l, r, mid]
  ring

/-- Reciprocal quantum factorial, extended by zero to negative arguments. -/
def invFact (k : ℕ) (n : ℤ) : ℝ := if 0 ≤ n then (qFactorial k n.toNat)⁻¹ else 0

theorem invFact_shift (k : ℕ) (n : ℤ) (bound : n ≤ k+1) :
    bracket k n * invFact k n = invFact k (n-1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [invFact, not_le.mpr hn, show ¬1 ≤ n by omega]
  · simp [invFact]
  obtain ⟨j,hj⟩ : ∃ j : ℕ, n = (j:ℤ)+1 := ⟨(n-1).toNat, by omega⟩
  subst n
  let a : Weight k := ⟨j, by omega⟩
  have h := (qdim_pos k a).ne'
  have hs : qNumber k (j+1) = qdim k a := qNumber_succ k a
  have hf : qFactorial k (j+1) = qFactorial k j * qdim k a := qFactorial_succ k a
  rw [← Int.natCast_succ, bracket_nat, hs]
  simp [invFact, hf, h, show ¬(j:ℤ)+1 < 0 by omega]

/-- The symmetric Racah kernel `(-1)^v / (∏ᵢ [v-pᵢ]! ∏ⱼ [qⱼ-v]!)`. -/
def kernel (k : ℕ) (a b c d e f g h v : ℤ) : ℝ :=
  (-1 : ℝ)^v * (invFact k (v-a) * invFact k (v-b) * invFact k (v-c) * invFact k (v-d)) *
    (invFact k (e-v) * invFact k (f-v) * invFact k (g-v) * invFact k (h-v))

/-- Only indices between the largest lower and smallest upper bound contribute. -/
def series (k : ℕ) (a b c d e f g h : ℤ) : ℝ := ∑ᶠ v, kernel k a b c d e f g h v

theorem kernel_support {k : ℕ} {a b c d e f g h v : ℤ}
    (hn : kernel k a b c d e f g h v ≠ 0) :
    a ≤ v ∧ b ≤ v ∧ c ≤ v ∧ d ≤ v ∧ v ≤ e ∧ v ≤ f ∧ v ≤ g ∧ v ≤ h := by
  have pos {n : ℤ} (t : invFact k n ≠ 0) : 0 ≤ n := by
    by_contra he
    simp [invFact, he] at t
  simp only [kernel, ne_eq, mul_eq_zero, not_or] at hn
  obtain ⟨⟨_, ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩⟩, ⟨⟨⟨he, hf⟩, hg⟩, hh⟩⟩ := hn
  exact ⟨sub_nonneg.mp (pos ha), sub_nonneg.mp (pos hb), sub_nonneg.mp (pos hc),
    sub_nonneg.mp (pos hd), sub_nonneg.mp (pos he), sub_nonneg.mp (pos hf),
    sub_nonneg.mp (pos hg), sub_nonneg.mp (pos hh)⟩

/-- Translating all eight bounds changes the sign of the alternating sum. -/
theorem series_succ (k : ℕ) (a b c d e f g h : ℤ) :
    series k (a+1) (b+1) (c+1) (d+1) (e+1) (f+1) (g+1) (h+1) = -series k a b c d e f g h := by
  unfold series
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)), ← finsum_neg_distrib]
  apply finsum_congr
  intro v
  simp only [Equiv.coe_addRight, kernel, add_sub_add_right_eq_sub, zpow_add₀ (by norm_num :
    (-1 : ℝ) ≠ 0), zpow_one]
  ring

private theorem series_on (k : ℕ) (a b c d e f g h : ℤ) (l r : ℤ)
    (hl : l ≤ max (max a b) (max c d)) (hr : min (min e f) (min g h) ≤ r) :
    series k a b c d e f g h = ∑ v ∈ Finset.Icc l r, kernel k a b c d e f g h v := by
  apply finsum_eq_sum_of_support_subset
  intro v hv
  have := kernel_support (show kernel k a b c d e f g h v ≠ 0 from hv)
  exact Finset.mem_Icc.mpr (by omega)

set_option maxHeartbeats 800000 in
private theorem kernel_identity (k : ℕ) (a b c d e f g h v : ℤ)
    (balance : e+f+g+h = a+b+c+d+k+2)
    (ha : v-a ≤ k+1) (hb : v-b ≤ k+1) (hc : v-c ≤ k+1) (hd : v-d ≤ k+1)
    (he : e-v ≤ k+1) (hf : f-v ≤ k+1) (hg : g-v ≤ k+1) (hh : h-v ≤ k+1) :
    kernel k (a+1) (b+1) (c+1) (d+1) e f g h v + kernel k a b c d (e-1) (f-1) (g-1) (h-1) v =
    bracket k (h-a) * bracket k (h-b) * kernel k a b (c+1) (d+1) e f g h v +
    bracket k (e-c) * bracket k (f-c) * kernel k a b c d e f (g-1) (h-1) v -
    bracket k (g-d) * bracket k (g+h-a-b) * kernel k a b (c+1) d e f g (h-1) v := by
  simp only [kernel, sub_add_eq_sub_sub, sub_right_comm e 1 v, sub_right_comm f 1 v,
    sub_right_comm g 1 v, sub_right_comm h 1 v, ← invFact_shift k _ ha,
    ← invFact_shift k _ hb, ← invFact_shift k _ hc, ← invFact_shift k _ hd,
    ← invFact_shift k _ he, ← invFact_shift k _ hf, ← invFact_shift k _ hg, ← invFact_shift k _ hh]
  have eq := congrArg (· * kernel k a b c d e f g h v) (balanced_identity k a b c d e f g h v balance)
  simp only [add_mul, sub_mul, kernel] at eq
  convert eq using 1 <;> ring

set_option maxHeartbeats 800000 in
/-- A three-term recursion for a balanced sum. Only two of the lower and
two of the upper bounds vary. The width condition keeps shifted factorials
away from the first zero quantum integer `[k+2]`. -/
theorem series_recurrence (k : ℕ) (a b c d e f g h : ℤ)
    (balance : e+f+g+h = a+b+c+d+k+2)
    (width : min (min e f) (min g h) - min (min a b) (min c d) ≤ k+1 ∧
      max (max e f) (max g h) - max (max a b) (max c d) ≤ k+1) :
    bracket k (h-a) * bracket k (h-b) * series k a b (c+1) (d+1) e f g h +
    bracket k (e-c) * bracket k (f-c) * series k a b c d e f (g-1) (h-1) =
    bracket k (g-d) * bracket k (g+h-a-b) * series k a b (c+1) d e f g (h-1) := by
  let l := max (max a b) (max c d)
  let r := min (min e f) (min g h)
  have cancel : series k (a+1) (b+1) (c+1) (d+1) e f g h +
      series k a b c d (e-1) (f-1) (g-1) (h-1) = 0 := by
    simpa only [sub_add_cancel, neg_add_cancel] using
      congrArg (· + series k a b c d (e-1) (f-1) (g-1) (h-1))
        (series_succ k a b c d (e-1) (f-1) (g-1) (h-1))
  apply sub_eq_zero.mp
  rw [← cancel]
  have on := fun (a b c d e f g h : ℤ) => series_on k a b c d e f g h l r
  rw [on _ _ _ _ _ _ _ _ (by unfold l; omega) (by unfold r; omega),
    on _ _ _ _ _ _ _ _ (by unfold l; omega) (by unfold r; omega),
    on _ _ _ _ _ _ _ _ (by unfold l; omega) (by unfold r; omega),
    on _ _ _ _ _ _ _ _ (by unfold l; omega) (by unfold r; omega),
    on _ _ _ _ _ _ _ _ (by unfold l; omega) (by unfold r; omega)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mem_Icc] at hv
  dsimp [l, r] at hv
  symm
  apply kernel_identity _ _ _ _ _ _ _ _ _ _ balance <;> omega

end CatLib.SlTwo.Racah
