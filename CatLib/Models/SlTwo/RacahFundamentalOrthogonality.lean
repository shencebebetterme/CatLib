/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:55:39 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFundamentalPaths
public import CatLib.Models.SlTwo.RacahSymmetry
import Mathlib.Tactic.Ring

/-! # Orthogonality with a fundamental input

The fundamental Racah columns are supported on the two neighbors of the
output. Their dot products reduce to the two-by-two orthogonal matrix,
including the cases in which a neighbor lies outside the alcove.
Neither a pentagon nor a hexagon is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Racah
variable {k : ℕ}

/-- For every admissible column, the entries at the two potential neighbors
give its extension by zero to all row labels. -/
theorem racahF_one_eq_neighbors (hk : 1 ≤ k) (a b d y : Weight k)
    (hby : (channels k).allows b ⟨1, by omega⟩ y) (hay : (channels k).allows a y d)
    (z : Weight k) :
    racahF k a b ⟨1, by omega⟩ d z y =
      (if z.val+1 = d.val then fundamentalLower k a b d y else 0) +
      (if d.val+1 = z.val then fundamentalUpper k a b d y else 0) := by
  by_cases h : (channels k).allows a b z ∧ (channels k).allows z ⟨1, by omega⟩ d
  · rw [racahF_one hk a b d z y h.1 h.2 hby hay]
    rcases (allows_one_iff hk z d).mp h.2 with hl | hu
    · rw [ite_eq_left hl, ite_eq_right (by omega), add_zero]
      simp only [fundamentalEntry, fundamentalLower, ite_eq_left (show z.val < d.val by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left hu, zero_add]
      simp only [fundamentalEntry, fundamentalUpper, ite_eq_right (show ¬z.val < d.val by omega)]
  · have hz : racahF k a b ⟨1, by omega⟩ d z y = 0 := by
      by_contra hn
      have hs := racahF_supported _ _ _ _ _ _ _ hn
      simp only [Bool.and_eq_true] at hs
      exact h hs.1.1
    have hl (e : z.val+1 = d.val) : fundamentalLower k a b d y = 0 := by
      by_contra hn
      obtain ⟨w, hw, hw'⟩ := fundamentalLower_exists hk a b d y hby hay hn
      have ew : w = z := Fin.ext (by omega)
      exact h ⟨ew ▸ hw', (allows_one_iff hk z d).mpr (Or.inl e)⟩
    have hu (e : d.val+1 = z.val) : fundamentalUpper k a b d y = 0 := by
      by_contra hn
      obtain ⟨w, hw, hw'⟩ := fundamentalUpper_exists hk a b d y hby hay hn
      have ew : w = z := Fin.ext (by omega)
      exact h ⟨ew ▸ hw', (allows_one_iff hk z d).mpr (Or.inr e)⟩
    split_ifs <;> simp_all only [add_zero]

private theorem sum_single_support {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] (z : ℂ)
    (hex : z ≠ 0 → ∃ i, p i) (hu : ∀ i j, p i → p j → i = j) :
    ∑ i, (if p i then z else 0) = z := by
  by_cases h : z = 0
  · simp [h]
  obtain ⟨i, hi⟩ := hex h
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hi]
  · exact fun j _ hj => ite_eq_right fun he => hj (hu j i he hi)
  · simp

/-- The full dot product of two allowed columns equals the two-term
dot product, regardless of the number of actual row labels. -/
theorem racahF_one_column_dot (hk : 1 ≤ k) (a b d x y : Weight k)
    (hbx : (channels k).allows b ⟨1, by omega⟩ x) (hax : (channels k).allows a x d)
    (hby : (channels k).allows b ⟨1, by omega⟩ y) (hay : (channels k).allows a y d) :
    let c : Weight k := ⟨1, by omega⟩
    ∑ z, racahF k a b c d z x * racahF k a b c d z y =
      fundamentalLower k a b d x * fundamentalLower k a b d y +
      fundamentalUpper k a b d x * fundamentalUpper k a b d y := by
  dsimp only
  have term (z : Weight k) :
      racahF k a b ⟨1, by omega⟩ d z x * racahF k a b ⟨1, by omega⟩ d z y =
      (if z.val+1 = d.val then fundamentalLower k a b d x * fundamentalLower k a b d y else 0) +
      (if d.val+1 = z.val then fundamentalUpper k a b d x * fundamentalUpper k a b d y else 0) := by
    rw [racahF_one_eq_neighbors hk _ _ _ _ hbx hax, racahF_one_eq_neighbors hk _ _ _ _ hby hay]
    split_ifs <;> first | omega | simp
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  congr 1
  · apply sum_single_support
    · intro h
      obtain ⟨z, e, _⟩ := fundamentalLower_exists hk _ _ _ _ hbx hax (left_ne_zero_of_mul h)
      exact ⟨z, e⟩
    · intro i j hi hj
      exact Fin.ext (by omega)
  · apply sum_single_support
    · intro h
      obtain ⟨z, e, _⟩ := fundamentalUpper_exists hk _ _ _ _ hbx hax (left_ne_zero_of_mul h)
      exact ⟨z, e⟩
    · intro i j hi hj
      exact Fin.ext (by omega)

/-- Unconditional column orthogonality for `F(a,b,1;d)` at every positive level. -/
theorem racahF_columns_one (hk : 1 ≤ k) (a b d x y : Weight k) :
    let c : Weight k := ⟨1, by omega⟩
    ∑ z, racahF k a b c d z x * racahF k a b c d z y =
      if x = y ∧ ((channels k).allows b c x && (channels k).allows a x d) then 1 else 0 := by
  intro c
  have zero (i : Weight k) (hi : ¬ ((channels k).allows b c i ∧ (channels k).allows a i d))
      (z : Weight k) : racahF k a b c d z i = 0 := by
    by_contra hn
    have h := racahF_supported _ _ _ _ _ _ _ hn
    simp only [Bool.and_eq_true] at h
    exact hi ⟨h.1.2, h.2⟩
  by_cases hx : (channels k).allows b c x ∧ (channels k).allows a x d
  · by_cases hy : (channels k).allows b c y ∧ (channels k).allows a y d
    · rw [racahF_one_column_dot hk _ _ _ _ _ hx.1 hx.2 hy.1 hy.2]
      by_cases he : x = y
      · subst y
        rw [ite_eq_left ⟨rfl, (Bool.and_eq_true _ _).mpr hx⟩, ← sq, ← sq]
        exact fundamental_column_norm hk _ _ _ _ hx.1 hx.2
      · rw [ite_eq_right (by exact fun h => he h.1)]
        have hxy : x.val ≠ y.val := fun h => he (Fin.ext h)
        have e := (allows_one_iff hk b x).mp hx.1
        have f := (allows_one_iff hk b y).mp hy.1
        unfold fundamentalLower fundamentalUpper
        split_ifs <;> first | omega | ring
    · have hne : x ≠ y := fun h => hy (h ▸ hx)
      simp only [zero y hy, mul_zero, Finset.sum_const_zero, hne, false_and, ite_false]
  · simp only [zero x hx, zero_mul, Finset.sum_const_zero, Bool.and_eq_true, hx, and_false, ite_false]

end CatLib.SlTwo
