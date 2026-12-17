/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:45:01 +08:00
-/
import CatLib.Models.SlTwo.RacahOrthogonality

/-! Test the capped tetrahedral symmetry, a row at the vacuum independent of
the pentagon, and the orthogonality reduction for every level. -/

open CatLib.SlTwo
variable {k : ℕ} (a b c d x y : Weight k)

example : racahF k a y c x d b * racahF k b c c b y 0 =
    racahF k a b c d x y * racahF k x c c x d 0 :=
  racahF_cap_symmetry k a b c d x y

example (h : (channels k).allows a c d) :
    ∑ z, racahF k a 0 c d a z ^ 2 = 1 := by
  rw [Finset.sum_eq_single c]
  · rw [racahF_triangle k a c d h, one_pow]
  · intro z _ hz
    have e : racahF k a 0 c d a z = 0 := by
      by_contra hn
      have q := racahF_supported _ _ _ _ _ _ _ hn
      simp only [Bool.and_eq_true] at q
      simpa [allows_iff, Ne.symm hz] using q.1.2
    simp [e]
  · simp

example (p : ∀ i j l m n r s t u : Weight k, ∑ z,
      racahF k i j l s r z * racahF k i z m n s u * racahF k j l m u z t =
        racahF k r l m n s t * racahF k i j t n r u) (h : x ≠ y) :
    ∑ z, racahF k a b c d x z * racahF k a b c d y z = 0 := by
  simpa only [h, false_and, ite_false] using racahF_rows_of_pentagon k p a b c d x y

#print axioms CatLib.SlTwo.Racah.entry_cap_symmetry
#print axioms CatLib.SlTwo.racahF_cap_symmetry
#print axioms CatLib.SlTwo.racahF_rows_of_vacuum_pentagon
#print axioms CatLib.SlTwo.racahF_rows_of_pentagon
