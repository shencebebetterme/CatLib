/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:05:49 +08:00
-/
import CatLib.Models.SlTwo.RacahFundamentalRows
import CatLib.Models.SlTwo.RacahRanges
import CatLib.Models.SlTwo.RacahSeriesFormula
import CatLib.Models.SlTwo.RacahSeriesSupport

/-! # Fundamental labels and symmetric Racah sums

The lower-lower entry has a minus sign. The row and column identities are
unconditional, including at the alcove boundary. The series tests use
integer labels before truncation.
-/

open CatLib.SlTwo CatLib.SlTwo.Racah
variable {k : ℕ} (hk : 1 ≤ k) (a b d x y : Weight k)

example (hab : (channels k).allows a b x) (hxd : x.val + 1 = d.val)
    (hby : y.val + 1 = b.val) (hay : (channels k).allows a y d) :
    racahF k a b ⟨1, by omega⟩ d x y = -(fundamentalDiagonal k a b d : ℂ) := by
  rw [racahF_one hk a b d x y hab ((allows_one_iff hk x d).mpr (Or.inl hxd))
    ((allows_one_iff hk b y).mpr (Or.inr hby)) hay]
  simp [fundamentalEntry, show x.val < d.val by omega, show y.val < b.val by omega]

example (h : x ≠ y) :
    ∑ z, racahF k a b ⟨1, by omega⟩ d x z * racahF k a b ⟨1, by omega⟩ d y z = 0 := by
  simpa [h] using racahF_rows_one hk a b d x y

example (h : (channels k).allows b ⟨1, by omega⟩ x) (ha : (channels k).allows a x d) :
    ∑ z, racahF k a b ⟨1, by omega⟩ d z x ^ 2 = 1 := by
  simpa [sq, h, ha] using racahF_columns_one hk a b d x x

example (i j l m n : ℤ) (h₁ : Even (i+j+n)) (h₂ : Even (n+l+m))
    (h₃ : Even (j+l+(-1))) (h₄ : Even (i+(-1)+m)) :
    (base k i j l m n (-1)).sum k = 0 :=
  base_sum_zero_of_y_outside (Or.inl (by decide)) h₁ h₂ h₃ h₄

example (v : ℕ) (h : v ≤ k) : qFactorial k (v+1) * qFactorial k (k-v) = qFactorial k (k+1) := by
  simpa using qFactorial_complement k (v+1) (by omega)

example (c : Weight k) (hn : racahF k a b c d x y ≠ 0) :
    (base k a.val b.val c.val d.val x.val y.val).sum k ≠ 0 := by
  have h := racahF_supported _ _ _ _ _ _ _ hn
  simp only [Bool.and_eq_true] at h
  intro hz
  simp only [base, Frame.sum] at hz
  apply hn
  rw [racahF_eq_series k a b c d x y h.1.1.1 h.1.1.2 h.1.2 h.2]
  simp only [hz, mul_zero, Complex.ofReal_zero]

example (c e p z t : Weight k)
    (hab : (channels k).allows a b x) (hxc : (channels k).allows x c p)
    (hpe : (channels k).allows p ⟨1, by omega⟩ e) (hcz : (channels k).allows c ⟨1, by omega⟩ z)
    (hbz : (channels k).allows b z t) (hat : (channels k).allows a t e) :
    let w := frame k a b c e x p z t
    0 < w.u - w.s :=
  (frame_ranges hk hab hxc hpe hcz hbz hat).1.1

#print axioms CatLib.SlTwo.racahF_one
#print axioms CatLib.SlTwo.racahF_rows_one
#print axioms CatLib.SlTwo.racahF_columns_one
#print axioms CatLib.SlTwo.Racah.frame_ranges
#print axioms CatLib.SlTwo.Racah.base_support
#print axioms CatLib.SlTwo.Racah.base_allows
#print axioms CatLib.SlTwo.Racah.base_sum_zero_of_y_outside
#print axioms CatLib.SlTwo.Racah.delta_product
#print axioms CatLib.SlTwo.Racah.alternating_eq_series
#print axioms CatLib.SlTwo.racahF_eq_series
