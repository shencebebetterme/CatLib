/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:35:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeterminantComparison
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common filtration step for all contractions

This is the real-valued argument around (7.2) of Hexagon 2612.01644v2.
The two orders of a pair of filtrations have opposite determinant changes.
Retaining the positive changes controls a whole sequence of contractions
at one step, with the same choices of earlier subquotients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Finset

/-- Raw determinant values for two subobjects of the same normed object.
The nonnegative discrepancy is the loss for the addition quotient. -/
structure FiltrationSquare where
  ambient : ℝ
  left : ℝ
  right : ℝ
  join : ℝ
  meet : ℝ
  nonneg : 0 ≤ join + meet - left - right

namespace FiltrationSquare

variable (t : FiltrationSquare)

def theta : ℝ := t.join + t.meet - t.left - t.right

/-- First filter by the left subobject. In both orders list the intersection,
the left and right quotients by it, and the exterior quotient. -/
def first : Fin 4 → ℝ :=
  ![t.meet, t.left - t.meet, t.join - t.left, t.ambient - t.join]

/-- Filter by the right subobject first, with the same indexing of pieces. -/
def second : Fin 4 → ℝ :=
  ![t.meet, t.join - t.right, t.right - t.meet, t.ambient - t.join]

theorem first_sum : ∑ i, t.first i = t.ambient := by
  simp [Fin.sum_univ_four, first]

theorem second_sum : ∑ i, t.second i = t.ambient := by
  simp [Fin.sum_univ_four, second]
  ring

/-- The four-entry change table from §7. -/
theorem change :
    t.second - t.first = ![0, t.theta, -t.theta, 0] := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [second, first]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [second, first, theta]; ring
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [second, first, theta]; ring
  have h : i = 0 := Subsingleton.elim _ _
  simp [h, second, first]

theorem positive_change :
    ∑ i, max (t.second i - t.first i) 0 = t.theta := by
  have hθ : 0 ≤ t.theta := t.nonneg
  change ∑ i, max ((t.second - t.first) i) 0 = t.theta
  rw [t.change, Fin.sum_univ_four]
  simp [max_eq_left hθ, max_eq_right (neg_nonpos.mpr hθ)]

/-- The product norm has the same determinant on each piece in both orders.
After subtracting this common reference and normalizing by a common scale,
the weighted positive changes still recover the scaled discrepancy. Zero
weights may be used to pad missing subquotients. -/
theorem weighted_gain (w p q reference : Fin 4 → ℝ) (scale : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ scale)
    (hp : ∀ i, w i * p i = scale * (t.first i - reference i))
    (hq : ∀ i, w i * q i = scale * (t.second i - reference i)) :
    ∑ i, w i * max (q i - p i) 0 = scale * t.theta := by
  rw [← t.positive_change, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (hw i), mul_max_of_nonneg _ _ hs,
    mul_sub, hq, hp, ← mul_sub, sub_sub_sub_cancel_right, mul_zero, mul_zero]

end FiltrationSquare

/-- Assemble disjoint contributions of the left quotient in the four-piece
tables. The other refinements only increase the sum of positive changes.
The subsets are allowed to be empty when the corresponding discrepancy is
zero. Only the raw changes on these subsets need to be identified. -/
theorem defects_le_of_squares {n r : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    (w p q : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (t : ℕ → FiltrationSquare) (scale defect : ℕ → ℝ) (rows : ℕ → Finset (Fin r))
    (disjoint : Set.PairwiseDisjoint (↑(range n) : Set ℕ) rows)
    (changes : ∀ j < n, ∑ i ∈ rows j, w i * (q i - p i) =
      scale j * ((t j).second 1 - (t j).first 1))
    (bound : ∀ j < n, defect j ≤ ξ * (scale j * (t j).theta)) :
    ∑ j ∈ range n, defect j ≤ ξ * ∑ i, w i * max (q i - p i) 0 := by
  calc
    _ ≤ ξ * ∑ i ∈ (range n).biUnion rows, w i * max (q i - p i) 0 := by
      rw [sum_biUnion disjoint, mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have he : (t j).second 1 - (t j).first 1 = (t j).theta :=
        congrFun (t j).change 1
      refine (bound j hj').trans (mul_le_mul_of_nonneg_left ?_ hξ)
      rw [← he, ← changes j hj']
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (hw i) (le_max_right _ _)) hξ

/-- A finite branching system of subquotients. The refinement sets depend on
the current subquotient. The normalized determinant values along the middle
contractions use the common denominator `w(D₀)`, so in the application
`ξ = w(P)² w(Ξ)`. The geometric estimates enter as `loss` and `defects_le`. -/
structure FiltrationPath (n m : ℕ) (C ξ : ℝ) where
  W : ℕ → Type
  start : W 0
  b : ∀ i, W i → ℝ
  hb : ∀ i, i ≤ m → ∀ U, |b i U| ≤ C
  count : ∀ i, W i → ℕ
  weight : ∀ i (U : W i), Fin (count i U) → ℝ
  first : ∀ i (U : W i), Fin (count i U) → ℝ
  second : ∀ i (U : W i), Fin (count i U) → ℝ
  positive : ∀ i, i < m → ∀ U j, 0 < weight i U j
  mass : ∀ i, i < m → ∀ U, ∑ j, weight i U j = 1
  mean : ∀ i, i < m → ∀ U, ∑ j, weight i U j * first i U j = b i U
  child : ∀ i, i < m → ∀ U j, ∃ V, b (i+1) V = max (first i U j) (second i U j)
  value : ∀ i, W i → ℕ → ℝ
  defect : ∀ i, W i → ℕ → ℝ
  loss : ∀ i, i < m → ∀ U j, j < n → value i U j - value i U (j+1) ≤ defect i U j
  defects_le : ∀ i, i < m → ∀ U, ∑ j ∈ range n, defect i U j ≤
    ξ * ∑ a, weight i U a * max (second i U a - first i U a) 0

namespace FiltrationPath
variable {n m : ℕ} {C ξ : ℝ} (a : FiltrationPath n m C ξ)

/-- One choice improving the normalized discrepancy controls every defect
at the current stage, including all summands of the auxiliary sum. -/
theorem advance (hξ : 0 < ξ) (i : ℕ) (hi : i < m) (U : a.W i) :
    ∃ V, ∑ j ∈ range n, a.defect i U j ≤ ξ * (a.b (i+1) V - a.b i U) := by
  obtain ⟨j, hj⟩ := exists_better_refinement (a.weight i U) (a.first i U) (a.second i U)
    (a.positive i hi U) (a.mass i hi U) (a.b i U) (a.mean i hi U)
  obtain ⟨V, hV⟩ := a.child i hi U j
  refine ⟨V, ?_⟩
  rw [hV]
  exact (a.defects_le i hi U).trans (mul_le_mul_of_nonneg_left hj hξ.le)

/-- The common filtration step controlling the summed defects, as in (7.2). -/
theorem exists_defect_step (hm : 0 < m) (hξ : 0 < ξ) :
    ∃ i < m, ∃ U : a.W i, ∑ j ∈ range n, a.defect i U j ≤ 2 * C * ξ / m :=
  exists_small_defect hm hξ a.start a.b (fun i U => ∑ j ∈ range n, a.defect i U j)
    a.hb (a.advance hξ)

/-- The net determinant loss at a single chosen step for all contractions. -/
theorem exists_step (hm : 0 < m) (hξ : 0 < ξ) :
    ∃ i < m, ∃ U : a.W i, a.value i U 0 - a.value i U n ≤ 2 * C * ξ / m := by
  obtain ⟨i, hi, U, hU⟩ := a.exists_defect_step hm hξ
  exact ⟨i, hi, U, (contraction_loss_le n _ _ (a.loss i hi U)).trans hU⟩

end FiltrationPath
end CatLib.Frobenius
