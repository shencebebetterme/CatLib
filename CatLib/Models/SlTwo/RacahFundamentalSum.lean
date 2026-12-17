/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:49:12 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFundamentalBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Collapse of the Racah sum for a fundamental input

The faces incident to an edge of weight `1` contribute inverse quantum
dimensions. Each of the remaining four combinations of neighbors has
one summand. After squaring its positive magnitude, adjacent quantum
factorials cancel by `[n]! = [n−1]! [n]`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
namespace Racah

private theorem fac_step (k n : ℕ) :
    qFactorial k (n+1) = qFactorial k n * qNumber k (n+1) := by
  simp only [qFactorial, Finset.prod_range_succ]

private theorem fac_pred (k n : ℕ) (hn : 0 < n) :
    qFactorial k n = qFactorial k (n-1) * qNumber k n := by
  simpa only [Nat.sub_add_cancel hn] using fac_step k (n-1)

private theorem fac_one (k : ℕ) : qFactorial k 1 = 1 := by
  simpa using fac_step k 0

private theorem delta_one (k n : ℕ) (hn : n < k) :
    deltaSq k (n+1) 1 n = (qNumber k (n+1) * qNumber k (n+2))⁻¹ := by
  have hf := qFactorial_pos k n (by omega)
  unfold deltaSq
  simp only [show (n+1+1+n)/2 = n+1 by omega, Nat.sub_self, Nat.add_sub_cancel,
    Nat.add_sub_cancel_left, qFactorial_zero, fac_one, one_mul, mul_one]
  rw [fac_step k (n+1), fac_step k n]
  field_simp

/-- A triangle incident to the fundamental edge removes the intermediate
dimension `[x+1]` and replaces it by `1/[d+1]`. -/
theorem delta_one_cancel {k d x : ℕ} (hd : d ≤ k) (hx : x ≤ k)
    (h : x+1 = d ∨ d+1 = x) :
    qNumber k (x+1) * deltaSq k x 1 d = (qNumber k (d+1))⁻¹ := by
  have hq := qNumber_pos k (x+1) (by omega) (by omega)
  rcases h with rfl | rfl
  · rw [deltaSq_reflect, delta_one k x (by omega), mul_inv_rev, mul_comm (qNumber k (x+2))⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  · rw [delta_one k d (by omega), mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]

private theorem collapse {k a b d x y p z : ℕ} {w v : ℝ}
    (hb : b ≤ k) (hd : d ≤ k) (hx : x ≤ k) (hy : y ≤ k)
    (hxd : x+1 = d ∨ d+1 = x) (hby : y+1 = b ∨ b+1 = y)
    (hp : (a+b+1+d)/2 = p)
    (hs : alternating k ((a+b+x)/2) ((x+1+d)/2) ((b+1+y)/2) ((a+y+d)/2)
      ((a+b+1+d)/2) ((a+x+1+y)/2) ((b+x+d+y)/2) = (-1)^z * w)
    (hw : 0 < w) (h : deltaSq k a b x * deltaSq k a y d * w^2 = v) :
    entry k a b 1 d x y = (-1)^(p+z) *
      Real.sqrt (v / (qNumber k (b+1) * qNumber k (d+1))) := by
  have rad :
      qNumber k (x+1) * qNumber k (y+1) * deltaSq k a b x * deltaSq k x 1 d *
        deltaSq k b 1 y * deltaSq k a y d * w^2 =
      v / (qNumber k (b+1) * qNumber k (d+1)) := by
    rw [deltaSq_reflect k b 1 y, ← h, div_eq_mul_inv, mul_inv_rev,
      ← delta_one_cancel hd hx hxd, ← delta_one_cancel hb hy hby]
    ac_rfl
  unfold entry
  rw [hs, hp, pow_add, ← rad, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hw.le]
  ac_rfl

private theorem fac_small (k n : ℕ) (h : n ≤ 1) : qFactorial k n = 1 := by
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
  · exact qFactorial_zero k
  · exact fac_one k

private theorem single_term {k p₁ p₂ p₃ p₄ q₁ q₂ q₃ z n r t s : ℕ}
    (hl : max (max p₁ p₂) (max p₃ p₄) = z) (hu : min k (min q₁ (min q₂ q₃)) = z)
    (hn : z+1 = n) (h₁ : z-p₁ ≤ 1) (h₂ : z-p₂ = r) (h₃ : z-p₃ = t) (h₄ : z-p₄ ≤ 1)
    (h₅ : q₁-z ≤ 1) (h₆ : q₂-z ≤ 1) (h₇ : q₃-z = s) :
    alternating k p₁ p₂ p₃ p₄ q₁ q₂ q₃ = (-1)^z *
      (qFactorial k n / (qFactorial k r * qFactorial k t * qFactorial k s)) := by
  rw [alternating, hl, hu, Finset.Icc_self, Finset.sum_singleton, hn, fac_small k _ h₁,
    fac_small k _ h₄, fac_small k _ h₅, fac_small k _ h₆, h₂, h₃, h₇]
  simp only [one_mul, mul_one, mul_div_assoc]

private theorem face {k a b x n s t r : ℕ}
    (hn : (a+b+x)/2 + 1 = n) (hs : (a+b+x)/2 - a = s)
    (ht : (a+b+x)/2 - b = t) (hr : (a+b+x)/2 - x = r) :
    deltaSq k a b x = qFactorial k s * qFactorial k t * qFactorial k r / qFactorial k n := by
  simp only [deltaSq, hn, hs, ht, hr]

/-- The `up,up` neighbors of `d,b` in the one-edge Racah sum. -/
theorem entry_one_up_up {k a b d x y p s t r : ℕ}
    (hb : b ≤ k) (hd : d ≤ k) (hx : x ≤ k) (hy : y ≤ k)
    (hxd : d+1 = x) (hby : b+1 = y)
    (ha : a+s = p) (hbt : b+t = p) (hdr : d+r = p) (hsum : s+t+r = p+1)
    (hp : p ≤ k) (ht : 0 < t) (hr : 0 < r) :
    entry k a b 1 d x y = Real.sqrt
      ((qNumber k t * qNumber k r) / (qNumber k (b+1) * qNumber k (d+1))) := by
  have hn := qFactorial_pos k (p+1) (by omega)
  have hs' := qFactorial_pos k s (by omega)
  have ht' := qFactorial_pos k (t-1) (by omega)
  have hr' := qFactorial_pos k (r-1) (by omega)
  refine (collapse (a := a) (p := p) (z := p) (v := qNumber k t * qNumber k r)
    (w := qFactorial k (p+1) / (qFactorial k (r-1) * qFactorial k (t-1) * qFactorial k s))
    hb hd hx hy (by omega) (by omega) (by omega) ?_ (by positivity) ?_).trans ?_
  · apply single_term <;> omega
  · rw [face (n := (p+1)) (s := s) (t := t) (r := r-1)
      (by omega) (by omega) (by omega) (by omega),
      face (n := p+1) (s := s) (t := t-1) (r := r)
        (by omega) (by omega) (by omega) (by omega),
      fac_pred k t ht, fac_pred k r hr]
    field_simp
  · rw [pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- The `up,down` neighbors of `d,b` in the one-edge Racah sum. -/
theorem entry_one_up_down {k a b d x y p s t r : ℕ}
    (hb : b ≤ k) (hd : d ≤ k) (hx : x ≤ k) (hy : y ≤ k)
    (hxd : d+1 = x) (hby : y+1 = b)
    (ha : a+s = p) (hbt : b+t = p) (hdr : d+r = p) (hsum : s+t+r = p+1)
    (hp : p ≤ k) (hs : 0 < s) (hr : 0 < r) :
    entry k a b 1 d x y = Real.sqrt
      ((qNumber k s * qNumber k (p+1)) / (qNumber k (b+1) * qNumber k (d+1))) := by
  have hn := qFactorial_pos k (p+1) (by omega)
  have hs' := qFactorial_pos k (s-1) (by omega)
  have ht' := qFactorial_pos k t (by omega)
  have hr' := qFactorial_pos k (r-1) (by omega)
  refine (collapse (a := a) (p := p) (z := p) (v := qNumber k s * qNumber k (p+1))
    (w := qFactorial k (p+1) / (qFactorial k (r-1) * qFactorial k t * qFactorial k (s-1)))
    hb hd hx hy (by omega) (by omega) (by omega) ?_ (by positivity) ?_).trans ?_
  · apply single_term <;> omega
  · rw [face (n := (p+1)) (s := s) (t := t) (r := r-1)
      (by omega) (by omega) (by omega) (by omega),
      face (n := p) (s := s-1) (t := t) (r := r-1)
        (by omega) (by omega) (by omega) (by omega),
      fac_pred k s hs, fac_step k p]
    have hfp := qFactorial_pos k p (by omega)
    have hqp := qNumber_pos k (p+1) (by omega) (by omega)
    field_simp
  · rw [pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- The `down,up` neighbors of `d,b` in the one-edge Racah sum. -/
theorem entry_one_down_up {k a b d x y p s t r : ℕ}
    (hb : b ≤ k) (hd : d ≤ k) (hx : x ≤ k) (hy : y ≤ k)
    (hxd : x+1 = d) (hby : b+1 = y)
    (ha : a+s = p) (hbt : b+t = p) (hdr : d+r = p) (hsum : s+t+r = p+1)
    (hp : p ≤ k) (hs : 0 < s) (ht : 0 < t) :
    entry k a b 1 d x y = Real.sqrt
      ((qNumber k s * qNumber k (p+1)) / (qNumber k (b+1) * qNumber k (d+1))) := by
  have hn := qFactorial_pos k (p+1) (by omega)
  have hs' := qFactorial_pos k (s-1) (by omega)
  have ht' := qFactorial_pos k (t-1) (by omega)
  have hr' := qFactorial_pos k r (by omega)
  refine (collapse (a := a) (p := p) (z := p) (v := qNumber k s * qNumber k (p+1))
    (w := qFactorial k (p+1) / (qFactorial k r * qFactorial k (t-1) * qFactorial k (s-1)))
    hb hd hx hy (by omega) (by omega) (by omega) ?_ (by positivity) ?_).trans ?_
  · apply single_term <;> omega
  · rw [face (n := p) (s := s-1) (t := t-1) (r := r)
      (by omega) (by omega) (by omega) (by omega),
      face (n := p+1) (s := s) (t := t-1) (r := r)
        (by omega) (by omega) (by omega) (by omega),
      fac_pred k s hs, fac_step k p]
    have hfp := qFactorial_pos k p (by omega)
    have hqp := qNumber_pos k (p+1) (by omega) (by omega)
    field_simp
  · rw [pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- The `down,down` neighbors of `d,b` in the one-edge Racah sum. -/
theorem entry_one_down_down {k a b d x y p s t r : ℕ}
    (hb : b ≤ k) (hd : d ≤ k) (hx : x ≤ k) (hy : y ≤ k)
    (hxd : x+1 = d) (hby : y+1 = b)
    (ha : a+s = p) (hbt : b+t = p) (hdr : d+r = p) (hsum : s+t+r = p+1)
    (hp : p ≤ k+1) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    entry k a b 1 d x y = -Real.sqrt
      ((qNumber k t * qNumber k r) / (qNumber k (b+1) * qNumber k (d+1))) := by
  have hn := qFactorial_pos k p (by omega)
  have hs' := qFactorial_pos k (s-1) (by omega)
  have ht' := qFactorial_pos k (t-1) (by omega)
  have hr' := qFactorial_pos k (r-1) (by omega)
  refine (collapse (a := a) (p := p) (z := (p-1)) (v := qNumber k t * qNumber k r)
    (w := qFactorial k p / (qFactorial k (r-1) * qFactorial k (t-1) * qFactorial k (s-1)))
    hb hd hx hy (by omega) (by omega) (by omega) ?_ (by positivity) ?_).trans ?_
  · apply single_term <;> omega
  · rw [face (n := p) (s := s-1) (t := t-1) (r := r)
      (by omega) (by omega) (by omega) (by omega),
      face (n := p) (s := s-1) (t := t) (r := r-1)
        (by omega) (by omega) (by omega) (by omega),
      fac_pred k t ht, fac_pred k r hr]
    field_simp
  · rw [show p + (p-1) = (p-1)+(p-1)+1 by omega, pow_succ, pow_add, ← mul_pow,
      neg_mul_neg, one_mul, one_pow, one_mul, neg_one_mul]

end Racah
end CatLib.SlTwo
