/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:06:12 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahRadicals
public import CatLib.Models.SlTwo.RacahSeriesFormula
public import CatLib.Models.SlTwo.GeneratorPentagon

/-! # Paths at the walls of the level alcove

We extend functions on `0,…,k` by zero to integer arguments. This puts
`t-1` and `t+1` on the same footing even when one of them is outside the
alcove. A vanishing series makes the corresponding matrix entry zero
independently of the face inequalities.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

/-- Extend a weight function by zero beyond the two walls. -/
def extend {k : ℕ} {K : Type} [Zero K] (f : Weight k → K) (y : ℤ) : K :=
  if h : 0 ≤ y ∧ y ≤ k then f ⟨y.toNat, by omega⟩ else 0

@[simp] theorem extend_val {k : ℕ} {K : Type} [Zero K] (f : Weight k → K) (y : Weight k) :
    extend f y.val = f y := by
  unfold extend
  rw [dite_eq_left (by omega)]
  congr 1

theorem neighborSum_eq_extend {k : ℕ} {K : Type} [AddZeroClass K]
    (t : Weight k) (f : Weight k → K) :
    neighborSum t f = extend f (t.val-1 : ℤ) + extend f (t.val+1 : ℤ) := by
  unfold neighborSum extend
  congr 1
  · split
    · rw [dite_eq_left (by omega)]
      congr 1
      ext
      dsimp
      omega
    · rw [dite_eq_right (by omega)]
  · split
    · rw [dite_eq_left (by omega)]
      congr 1
    · rw [dite_eq_right (by omega)]

/-- Symmetric form with the series and the normalizing factor separated. -/
theorem matrix_eq_normal {k : ℕ} {a b c d x y : Weight k}
    (hab : (channels k).allows a b x) (hxc : (channels k).allows x c d)
    (hbc : (channels k).allows b c y) (hay : (channels k).allows a y d) :
    let v := base k a.val b.val c.val d.val x.val y.val
    racahF k a b c d x y =
      (((-1 : ℝ)^v.m * v.normal k (qdim k x) (qdim k y) * v.sum k : ℝ) : ℂ) := by
  rw [racahF_eq_series k a b c d x y hab hxc hbc hay]
  dsimp only [base, Frame.normal, Frame.vol, Frame.sum]
  rw [mul_div_assoc]

theorem matrix_zero_of_sum_zero {k : ℕ} {a b c d x y : Weight k}
    (hn : (base k a.val b.val c.val d.val x.val y.val).sum k = 0) :
    racahF k a b c d x y = 0 := by
  by_contra h
  have hs := racahF_supported _ _ _ _ _ _ _ h
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨hab, hxc⟩, hbc⟩, hay⟩ := hs
  rw [matrix_eq_normal hab hxc hbc hay, hn, mul_zero, Complex.ofReal_zero] at h
  contradiction

variable {k : ℕ} {a b c e x p z t : Weight k}
  (hk : 1 ≤ k) (hab : (channels k).allows a b x) (hxc : (channels k).allows x c p)
  (hcz : (channels k).allows c ⟨1, by omega⟩ z)
  (hbz : (channels k).allows b z t) (hat : (channels k).allows a t e)

include hab hxc hcz hbz hat in
/-- The external trees fix the parities of the center and both neighboring
tetrahedra, whether or not the intermediate channels occur. -/
theorem path_parities :
    Even ((a.val : ℤ)+b.val+x.val) ∧ Even ((x.val : ℤ)+z.val+e.val) ∧
    Even ((b.val : ℤ)+z.val+t.val) ∧ Even ((a.val : ℤ)+t.val+e.val) ∧
    Even ((x.val : ℤ)+c.val+p.val) ∧
    ∀ y : ℤ, y+1 = t.val ∨ (t.val : ℤ)+1 = y →
      Even ((b.val : ℤ)+c.val+y) ∧ Even ((a.val : ℤ)+y+p.val) := by
  rw [allows_one_iff hk] at hcz
  simp only [allows_iff, fusion_eq_one_iff, Nat.even_iff] at hab hxc hbz hat
  simp only [Int.even_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro y hy
  omega

end CatLib.SlTwo.Racah
