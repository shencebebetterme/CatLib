/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! # Positive dimension characters of fusion tables -/

@[expose] public section

namespace CatLib.FusionTable

variable {n : ℕ} {t : CatLib.FusionTable n} {d e : Fin n → ℝ}

/-- A positive real character on the distinguished basis, specified by its product rule. -/
structure DimensionCharacter (t : CatLib.FusionTable n) (d : Fin n → ℝ) : Prop where
  positive : ∀ i, 0 < d i
  map_mul : ∀ i j, d i * d j = ∑ k, (t i j k : ℝ) * d k

/-- Coefficients of the product of a basis element with a weighted sum of simples. -/
def leftAction (t : CatLib.FusionTable n) (i : Fin n) (w : Fin n → ℕ) (k : Fin n) : ℕ :=
  ∑ j, w j * t i j k

/-- Coefficients obtained by acting with the sum of the squares of the basis elements. -/
def weightedColumn (t : CatLib.FusionTable n) (w : Fin n → ℕ) (k : Fin n) : ℕ :=
  ∑ i, t.leftAction i (t.leftAction i w) k

namespace DimensionCharacter

theorem eval_leftAction (h : t.DimensionCharacter d) (i : Fin n) (w : Fin n → ℕ) :
    ∑ k, (t.leftAction i w k : ℝ) * d k = d i * ∑ j, (w j : ℝ) * d j := by
  simp only [leftAction, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← h.map_mul, mul_left_comm (w _ : ℝ)]
  rw [Finset.mul_sum]

/-- An integer column estimate bounds the global dimension of every positive character. -/
theorem global_le [NeZero n] (h : t.DimensionCharacter d) (w : Fin n → ℕ) (B : ℕ)
    (hw : ∀ k, 0 < w k) (hB : ∀ k, t.weightedColumn w k ≤ B * w k) :
    ∑ i, d i ^ 2 ≤ (B : ℝ) := by
  have hpos : 0 < ∑ j, (w j : ℝ) * d j :=
    Finset.sum_pos (fun j _ => mul_pos (by exact_mod_cast hw j) (h.positive j))
      Finset.univ_nonempty
  apply le_of_mul_le_mul_right _ hpos
  calc
    (∑ i, d i ^ 2) * (∑ j, (w j : ℝ) * d j) =
        ∑ k, (t.weightedColumn w k : ℝ) * d k := by
      simp only [weightedColumn, Nat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun k i => (t.leftAction i (t.leftAction i w) k : ℝ) * d k)]
      simp_rw [h.eval_leftAction, pow_two, mul_assoc]
    _ ≤ ∑ k, ((B : ℝ) * (w k : ℝ)) * d k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hB k) (h.positive k).le
    _ = _ := by simp only [mul_assoc, Finset.mul_sum]

private theorem le_of_positive (h : t.DimensionCharacter d) (h' : t.DimensionCharacter e)
    (i : Fin n) : d i ≤ e i := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun k => d k / e k)
    ⟨i, Finset.mem_univ i⟩
  have bound (k : Fin n) : d k * e j ≤ e k * d j := by
    have := (div_le_div_iff₀ (h'.positive k) (h'.positive j)).mp (hj k (Finset.mem_univ k))
    linarith
  apply le_of_mul_le_mul_right _ (mul_pos (h.positive j) (h'.positive j))
  calc
    d i * (d j * e j) = ∑ k, (t i j k : ℝ) * (d k * e j) := by
      rw [← mul_assoc, h.map_mul, Finset.sum_mul]; simp only [mul_assoc]
    _ ≤ ∑ k, (t i j k : ℝ) * (e k * d j) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bound k) (Nat.cast_nonneg _)
    _ = e i * (d j * e j) := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← h'.map_mul]; ring

/-- Positive dimension characters on the same table agree on every basis element. -/
theorem unique (h : t.DimensionCharacter d) (h' : t.DimensionCharacter e) : d = e :=
  funext fun i => le_antisymm (le_of_positive h h' i) (le_of_positive h' h i)

end DimensionCharacter
end CatLib.FusionTable
