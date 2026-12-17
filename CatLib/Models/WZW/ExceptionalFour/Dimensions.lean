/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:44:06 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Fusion
public import CatLib.LinearAlgebra.AdjacencyEigenvector

/-! # Dimensions of the nine level-four G₂ simples

The coefficients in the basis one and the square root of six are
verified against the fusion graph of the seven-dimensional representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def y : ℝ := Real.sqrt 6
theorem y_pos : 0 < y := by unfold y; positivity
theorem y_sq : y ^ 2 = 6 := Real.sq_sqrt (by norm_num)

def code (i : Label) := 10 * i.val 0 + i.val 1

def coeff (i : Label) : ℕ × ℕ := match code i with
  | 0 => (1,0)
  | 1 | 20 => (2,1)
  | 2 | 12 => (4,2)
  | 3 => (5,2)
  | 4 | 10 => (3,1)
  | 11 => (6,2)
  | _ => (0,0)

def pairVal : (ℕ × ℕ) →+ ℝ where
  toFun a := a.1 + a.2 * y
  map_zero' := by simp
  map_add' := by intros; simp; ring

private def timesVector (a : ℕ × ℕ) : ℕ × ℕ := (2*a.1 + 6*a.2,a.1 + 2*a.2)

private theorem step : ∀ i, ∑ j ∈ neighbors i, coeff j = timesVector (coeff i) := by
  decide +kernel

private theorem eigen (i : Label) :
    ∑ j ∈ neighbors i, pairVal (coeff j) = (2 + y) * pairVal (coeff i) := by
  rw [← map_sum, step]
  simp only [pairVal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, timesVector]
  push_cast
  linear_combination -((coeff i).2 : ℝ) * y_sq

private def depth (i : Label) := 2*i.val 0 + i.val 1

/-- The positive graph eigenvector is uniquely normalized at the vacuum. -/
theorem dim_eq (i : Label) : dim i = pairVal (coeff i) := by
  have tree : ∀ a, a ≠ empty → ∃ b, b ∈ neighbors a ∧ a ∈ neighbors b ∧ depth b < depth a := by
    decide +kernel
  have p (a) : 0 < pairVal (coeff a) := by
    have := y_pos
    have ha := (show ∀ i, 0 < (coeff i).1 by decide +kernel) a
    change 0 < ((coeff a).1 : ℝ) + (coeff a).2 * y
    positivity
  have unit : pairVal (coeff empty) = 1 := by
    rw [show coeff empty = (1,0) by decide]
    simp [pairVal]
  exact congrFun (adjacency_eigenvector_unique neighbors empty depth tree
    dim_pos p dim_vector eigen dim_empty unit) i

theorem dim_extra : dim extra = 5 + 2*y := by
  rw [dim_eq, show coeff extra = (5,2) by decide]
  norm_num [pairVal]

theorem two_lt_extra : 2 < dim extra := by
  rw [dim_extra]
  linarith [y_pos]

def dimPair (i : Label) : ℕ × ℕ :=
  let a := coeff i
  (a.1^2 + 6*a.2^2,2*a.1*a.2)

theorem dim_sq (i : Label) : dim i ^ 2 = pairVal (dimPair i) := by
  rw [dim_eq]
  simp only [pairVal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dimPair]
  push_cast
  linear_combination ((coeff i).2 : ℝ)^2 * y_sq

theorem S_globalFPDim : fusionGlobalFPDim (C := S) ℂ = (2 + 2 * dim extra) ^ 2 := by
  have tot : ∑ i : Label, dimPair i = (240,96) := by decide +kernel
  let := SimpleClass.fintype ℂ S
  rw [fusionGlobalFPDim_numbering ℂ labels]
  change ∑ i : Label, dim i ^ 2 = _
  simp only [dim_sq, ← map_sum, tot,dim_extra]
  norm_num [pairVal]
  linear_combination -16 * y_sq

end CatLib.WZW.ExceptionalFour
