/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:24:08 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Dimensions

/-! # Squared dimensions and global dimension at type A₃, level four -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The two coefficients of the squared dimension in the basis
one and the positive square root of two. -/
def dimPair (a : Label) : ℕ × ℕ := match code a with
  | 0 | 4 | 40 | 400 => (1,0)
  | 1 | 3 | 13 | 31 | 100 | 130 | 300 | 310 => (4,2)
  | 2 | 10 | 22 | 30 | 103 | 200 | 220 | 301 => (6,4)
  | 11 | 21 | 102 | 110 | 112 | 120 | 201 | 211 => (20,14)
  | 12 | 101 | 121 | 210 => (17,12)
  | 20 | 202 => (12,8)
  | 111 => (48,32)
  | _ => 0

private theorem coeff_list : ∀ a : Label,
    (coeff a, dimPair a) = ((1,0,0,0),(1,0)) ∨
    (coeff a, dimPair a) = ((0,0,1,0),(4,2)) ∨
    (coeff a, dimPair a) = ((2,1,0,0),(6,4)) ∨
    (coeff a, dimPair a) = ((0,0,1,1),(20,14)) ∨
    (coeff a, dimPair a) = ((3,2,0,0),(17,12)) ∨
    (coeff a, dimPair a) = ((2,2,0,0),(12,8)) ∨
    (coeff a, dimPair a) = ((4,4,0,0),(48,32)) := by decide +kernel

def pairVal : (ℕ × ℕ) →+ ℝ where
  toFun d := d.1 + d.2 * y
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem dim_sq (a : Label) : dim a ^ 2 = pairVal (dimPair a) := by
  rw [dim_eq]
  have h := coeff_list a
  simp only [Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h <;> rw [h.1,h.2] <;> norm_num [val,pairVal]
  · exact v_sq
  · linear_combination y_sq
  · rw [← one_add_mul, mul_pow, v_sq]
    linear_combination (8 + 2*y) * y_sq
  · linear_combination 4 * y_sq
  · linear_combination 4 * y_sq
  · linear_combination 16 * y_sq

theorem S_globalFPDim : fusionGlobalFPDim (C := S) ℂ = (4 + 4 * dim adjointWeight) ^ 2 := by
  have tot : ∑ i : Label, dimPair i = (384,256) := by decide +kernel
  let := SimpleClass.fintype ℂ S
  rw [fusionGlobalFPDim_numbering ℂ labels]
  change ∑ i : Label, dim i ^ 2 = _
  simp only [dim_sq, ← map_sum, tot]
  rw [dim_eq, show coeff adjointWeight = (3,2,0,0) by decide]
  norm_num [val,pairVal]
  linear_combination -64 * y_sq

end CatLib.WZW.SpecialLinearFour
