/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:37:50 +08:00
-/
module

public import CatLib.FusionRing.Table.PositiveCharacter
public import CatLib.FusionRing.Table.CodegreeMatrix

/-! # Dimension bounds on fusion coefficients

Frobenius reciprocity and positivity bound the squared Euclidean norm of
each fusion-matrix row, including for noncommutative fusion rings.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {dual : Fin n → Fin n}

/-- The squared norm of a row of the fusion matrix of i is at most FPdim(i)².
Use reciprocity to estimate each summand, then sum the character equation. -/
theorem Laws.fusion_row_norm_le (h : t.Laws u dual) (i j : Fin n) :
    ∑ k, (t i j k : ℝ)^2 ≤ (t.fpDim i)^2 := by
  have hd := h.fpDim_dimensionCharacter
  have bound (k) : (t i j k : ℝ) * t.fpDim j ≤ t.fpDim i * t.fpDim k := by
    rw [h.reciprocity i j k, ← h.fpDim_dual i, hd.map_mul]
    exact Finset.single_le_sum (f := fun l => (t (dual i) k l : ℝ) * t.fpDim l)
      (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hd.positive l).le) (Finset.mem_univ j)
  apply le_of_mul_le_mul_right _ (hd.positive j)
  calc
    (∑ k, (t i j k : ℝ)^2) * t.fpDim j =
        ∑ k, (t i j k : ℝ) * ((t i j k : ℝ) * t.fpDim j) := by
      simp only [Finset.sum_mul, pow_two, mul_assoc]
    _ ≤ ∑ k, (t i j k : ℝ) * (t.fpDim i * t.fpDim k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bound k) (Nat.cast_nonneg _)
    _ = t.fpDim i ^ 2 * t.fpDim j := by
      simp_rw [mul_left_comm (t i j _ : ℝ) (t.fpDim i), ← Finset.mul_sum, ← hd.map_mul]
      ring

/-- Lemma 2.1. Each tensor multiplicity is at most the FP dimension of its
left input. The proof applies in every rank. -/
theorem Laws.coefficient_le_fpDim (h : t.Laws u dual) (i j k : Fin n) :
    (t i j k : ℝ) ≤ t.fpDim i := by
  have single := Finset.single_le_sum (f := fun k => (t i j k : ℝ)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  have bound := single.trans (h.fusion_row_norm_le i j)
  nlinarith only [bound, t.fpDim_nonneg i, Nat.cast_nonneg (α := ℝ) (t i j k)]

/-- Each of the three simple labels bounds the multiplicity of its fusion
triangle by its Frobenius–Perron dimension, including in noncommutative tables. -/
theorem Laws.coefficient_le_min_fpDim (h : t.Laws u dual) (i j k : Fin n) :
    (t i j k : ℝ) ≤ min (t.fpDim i) (min (t.fpDim j) (t.fpDim k)) := by
  have second (a b c : Fin n) : (t a b c : ℝ) ≤ t.fpDim b := by
    rw [h.dual_mul a b c,←h.fpDim_dual b]
    exact h.coefficient_le_fpDim _ _ _
  have cy := h.coeff_cyclic i j (dual k)
  rw [h.dual_involutive] at cy
  refine le_min (h.coefficient_le_fpDim ..) (le_min (second ..) ?_)
  rw [cy,←h.fpDim_dual k]
  exact second ..

/-- Diagonal entries of the ordinary Casimir are at most the global FP dimension. -/
theorem Laws.casimir_diagonal_le (h : t.Laws u dual) (j : Fin n) :
    ∑ i, ∑ k, (t i j k : ℝ)^2 ≤ t.globalFPDim :=
  Finset.sum_le_sum fun i _ => h.fusion_row_norm_le i j


/-- The squared multiplicity of the entire table is bounded by its global FP dimension. -/
theorem Laws.multiplicity_sq_le_globalFPDim (h : t.Laws u dual) :
    (t.multiplicity : ℝ)^2 ≤ t.globalFPDim := by
  have each (i j k : Fin n) : (t i j k : ℝ)^2 ≤ t.globalFPDim := by
    have sq := Finset.single_le_sum (f := fun l => (t.fpDim l)^2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (h.coefficient_le_fpDim i j k) 2).trans sq
  have bound : t.multiplicity ≤ ⌊Real.sqrt t.globalFPDim⌋₊ := by
    apply Finset.sup_le; intro i _
    apply Finset.sup_le; intro j _
    apply Finset.sup_le; intro k _
    exact Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (by exact Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mpr (each i j k))
  have nonneg : 0 ≤ t.globalFPDim := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (Real.le_sqrt (Nat.cast_nonneg _) nonneg).mp ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mp bound)

/-- A single dimension cutoff converts into a uniform integral search bound. -/
theorem Laws.multiplicity_le_of_globalFPDim_lt (h : t.Laws u dual) (b : ℕ)
    (cutoff : t.globalFPDim < ((b : ℝ)+1)^2) : t.multiplicity ≤ b := by
  by_contra! larger
  have le : (b : ℝ)+1 ≤ t.multiplicity := by exact_mod_cast larger
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) le 2)) (h.multiplicity_sq_le_globalFPDim.trans_lt cutoff)

end CatLib.FusionTable
