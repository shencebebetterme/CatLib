/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:43:42 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahBoundary
public import CatLib.Models.SlTwo.RacahSymmetry

/-! # Orthogonality of Racah rows from a vacuum pentagon

The pentagon on `a,b,c,c` with final channels `0,b` contracts the last
pair. Tetrahedral symmetry converts its two terminal factors into one
Racah coefficient and a cap independent of the summation variable.
This gives orthogonality after cancelling the nonzero cap.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

/-- Each admissible cap is nonzero since every quantum dimension is positive. -/
theorem racahF_cap_ne_zero (k : ℕ) (a b x : Weight k) (h : (channels k).allows a b x) :
    racahF k a b b a x 0 ≠ 0 := by
  rw [racahF_cap k a b x h]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (div_pos (qdim_pos k x) (mul_pos (qdim_pos k a) (qdim_pos k b)))))

/-- Tetrahedral symmetry with the cap factors attached. Both sides vanish
if one of the four faces is inadmissible. -/
theorem racahF_cap_symmetry (k : ℕ) (a b c d y u : Weight k) :
    racahF k a u c y d b * racahF k b c c b u 0 =
      racahF k a b c d y u * racahF k y c c y d 0 := by
  have paths :
      ((channels k).allows a u d && (channels k).allows d c y &&
        (channels k).allows u c b && (channels k).allows a b y) =
      ((channels k).allows a b y && (channels k).allows y c d &&
        (channels k).allows b c u && (channels k).allows a u d) := by
    rw [channels_reflect k d c y, channels_reflect k u c b]
    ac_rfl
  by_cases hp : ((channels k).allows a b y && (channels k).allows y c d &&
      (channels k).allows b c u && (channels k).allows a u d) = true
  · have h := hp
    simp only [Bool.and_eq_true] at h
    rw [racahF_cap k b c u h.1.2, racahF_cap k y c d h.1.1.2, racahF, racahF, paths,
      ite_eq_left hp, ite_eq_left hp]
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      using congrArg Complex.ofReal (Racah.entry_cap_symmetry a b c d y u h.1.2 h.1.1.2)
  · have hl : racahF k a u c y d b = 0 := by
      by_contra hn
      exact hp (paths.symm.trans (racahF_supported _ _ _ _ _ _ _ hn))
    have hr : racahF k a b c d y u = 0 := by
      by_contra hn
      exact hp (racahF_supported _ _ _ _ _ _ _ hn)
    rw [hl, hr, zero_mul, zero_mul]

/-- It suffices to know the single pentagon equation with output `y`
and final channels `0,b` to compute the dot product of rows `x,y`. -/
theorem racahF_rows_of_vacuum_pentagon (k : ℕ) (a b c d x y : Weight k)
    (pentagon : ∑ u, racahF k a b c d x u * racahF k a u c y d b * racahF k b c c b u 0 =
      racahF k x c c y d 0 * racahF k a b 0 y x b) :
    ∑ u, racahF k a b c d x u * racahF k a b c d y u =
      if x = y ∧ ((channels k).allows a b x && (channels k).allows x c d) then 1 else 0 := by
  by_cases hy : (channels k).allows a b y ∧ (channels k).allows y c d
  · apply mul_right_cancel₀ (racahF_cap_ne_zero k y c d hy.2)
    rw [Finset.sum_mul]
    simp_rw [mul_assoc, ← racahF_cap_symmetry k a b c d y, ← mul_assoc]
    rw [pentagon]
    by_cases he : x = y
    · subst x
      simp [hy.1, hy.2, racahF_right k a b y hy.1]
    · have hz : racahF k a b 0 y x b = 0 := by
        by_contra hn
        have h := racahF_supported _ _ _ _ _ _ _ hn
        simp only [Bool.and_eq_true] at h
        simpa [allows_iff, he] using h.1.1.2
      simp [he, hz]
  · have hz (u : Weight k) : racahF k a b c d y u = 0 := by
      by_contra hn
      have h := racahF_supported _ _ _ _ _ _ _ hn
      simp only [Bool.and_eq_true] at h
      exact hy h.1.1
    have hn : ¬ (x = y ∧ ((channels k).allows a b x && (channels k).allows x c d)) := by
      rintro ⟨rfl, h⟩
      exact hy (Bool.and_eq_true _ _ |>.mp h)
    simp only [hz, mul_zero, Finset.sum_const_zero, ite_eq_right hn]

/-- The scalar pentagon implies full row orthogonality at every level.
The diagonal is the indicator of the admissible left paths. -/
theorem racahF_rows_of_pentagon (k : ℕ)
    (pentagon : ∀ a b c d e x p z t : Weight k, ∑ y,
      racahF k a b c p x y * racahF k a y d e p t * racahF k b c d t y z =
        racahF k x c d e p z * racahF k a b z e x t)
    (a b c d x y : Weight k) :
    ∑ z, racahF k a b c d x z * racahF k a b c d y z =
      if x = y ∧ ((channels k).allows a b x && (channels k).allows x c d) then 1 else 0 :=
  racahF_rows_of_vacuum_pentagon k a b c d x y (pentagon a b c c y x d 0 b)

end CatLib.SlTwo
