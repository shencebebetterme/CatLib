/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:46:50 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.IsingRows
public import CatLib.Modular.RealizationObstruction

/-! # The spin obstruction in an Ising vacuum row

Balancing has fixed the diagonal on the first two labels. The four terms
in the second indicator of the remaining label have square one after
normalization precisely for the odd sixteenth roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum.IsingVacuumRow

variable {I : Type*} [Fintype I] [DecidableEq I] {D : ModularDatum ℂ I}
  {e : Fin 3 ≃ I} (h : D.IsingVacuumRow e)
local notation "x" => e 2
local notation "d" => D.S D.vacuum x
local notation "z" => Units.val ((D.T x)⁻¹)

include h

/-- The indicator is the cosine expression with the actual spin dimension. -/
theorem spin_indicator : D.indicator 2 x = d / 2 * (z ^ 2 + (z)⁻¹ ^ 2) := by
  have hu : D.S D.vacuum (e 0) = 1 := by rw [h.unit, D.dim_vacuum]
  have ht : (↑(D.T (e 0))⁻¹ : ℂ) = 1 := by rw [h.unit, D.T_vacuum, inv_one, Units.val_one]
  unfold indicator ModularData.bantaySum
  rw [h.globalDimension, ← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e (fun j => _ * _ * (_ * D.S D.vacuum j))]
  simp only [Fin.sum_univ_three, h.coeff, hu, ht, h.fermion_twist, h.fermion]
  norm_num [Ising.fusion]
  ring

/-- A precise arithmetic obstruction, also valid before a category is given. -/
theorem spin_indicator_sq_iff :
    D.indicator 2 x ^ 2 = 1 ↔ z ^ 8 = -1 := by
  have nz : z ≠ 0 := ((D.T x)⁻¹).ne_zero
  have factor : 2 * z ^ 4 * (D.indicator 2 x ^ 2 - 1) = z ^ 8 + 1 := by
    rw [h.spin_indicator]
    field_simp
    linear_combination (z^4 + 1)^2 * h.spin
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0)
    (pow_ne_zero 4 nz)), factor, eq_neg_iff_add_eq_zero]

theorem spin_twist_of_realizable (r : D.IsRealizable) : z ^ 8 = -1 := by
  apply h.spin_indicator_sq_iff.mp
  simpa only [h.spin_dual, ite_true] using r.indicator_two_sq x

end CatLib.ModularDatum.IsingVacuumRow
