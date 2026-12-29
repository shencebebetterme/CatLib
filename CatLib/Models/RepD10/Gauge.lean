/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:07:58 +08:00
-/
module

public import CatLib.Models.RepD10.Support
public import CatLib.FusionCategory.Matrix.Coherent

/-! # A unital choice of trivalent bases for the dihedral rule

The two recouplings used in the marked invariant transform by the
same scalar, even before fixing the gauge. Ten of our twelve pivots
are one-dimensional blocks. Two pentagons and a column of the inverse
force the remaining two pivots to be nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10.Symbols
open FSymbol FusionMat

/-- A gauge invariant for a fixed order of the doublets. -/
def phase (F : Table) : ℂ := -(F 3 2 3 1 3 3 / F 2 2 2 3 3 3)

theorem phase_gauge (F : Table) (g : Gauge) : phase (gauge g F) = phase F := by
  simp only [phase, FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val]
  have := (g 3 2 3).ne_zero
  have := (g 3 3 1).ne_zero
  have := (g 2 3 3).ne_zero
  have := (g 2 2 3).ne_zero
  field_simp

/-- A representative on each orbit obtained by normalizing twelve entries. -/
structure Fixed (F : Table) : Prop where
  f122323 : F 1 2 2 3 2 3 = 1
  f133031 : F 1 3 3 0 3 1 = 1
  f213223 : F 2 1 3 2 2 3 = 1
  f222333 : F 2 2 2 3 3 3 = 1
  f223032 : F 2 2 3 0 3 2 = 1
  f223233 : F 2 2 3 2 3 3 = 1
  f223302 : F 2 2 3 3 0 2 = 1
  f232122 : F 2 3 2 1 2 2 = 1
  f232332 : F 2 3 2 3 3 2 = 1
  f312232 : F 3 1 2 2 3 2 = 1
  f331103 : F 3 3 1 1 0 3 = 1
  f332123 : F 3 3 2 1 2 3 = 1

private def changeBasis (b6 b12 b19 b33 b34 b36 b37 b44 b48 b58 b80 b83 : ℂˣ) : Gauge
  | 1,1,0 => b6 * b12 * b58 * b80⁻¹
  | 1,2,2 => b58
  | 1,3,3 => b6 * b58
  | 2,1,2 => b6 * b19⁻¹ * b58
  | 2,2,0 => b33 * b37⁻¹ * b44⁻¹ * b48
  | 2,2,1 => b34⁻¹ * b36 * b37⁻¹ * b44⁻¹ * b48 * b80 * b83⁻¹
  | 2,2,3 => b33 * b44⁻¹ * b48
  | 2,3,3 => b33
  | 3,2,2 => b44
  | 3,3,0 => b34⁻¹ * b37⁻¹
  | 3,3,1 => b34⁻¹ * b37⁻¹ * b80
  | 3,3,2 => b36⁻¹ * b44 * b48⁻¹
  | _,_,_ => 1

variable {F G : Table} (h : Coherent N F G 0)
include h

private theorem offDiagonal_ne : F 2 3 2 3 3 2 ≠ 0 := by
  have h33 : F 2 2 2 3 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h88 : F 3 3 2 3 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have p := h.2.1 2 2 3 2 3 3 2 2 3
  simp (disch := decide +kernel) only [Fin.sum_univ_four, h.1.eq_zero,
    mul_zero, zero_mul, zero_add, add_zero] at p
  intro z
  rw [z, mul_zero] at p
  exact mul_ne_zero h88 h33 p

private theorem corner_ne : F 2 2 3 3 0 2 ≠ 0 := by
  have h19 : F 2 1 3 2 2 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h22 : F 2 2 1 1 0 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have l : ∀ {t u y}, N t u y → F 0 t u y t y = 1 :=
    h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 unit_left
  have p := h.2.1 2 2 1 3 3 0 1 3 2
  simp (disch := decide +kernel) only [Fin.sum_univ_four, h.1.eq_zero, l,
    mul_zero, zero_add, add_zero, one_mul] at p
  intro z
  rw [z, eq_comm] at p
  have t := (mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_right h19)).resolve_left h22
  have v := h.2.2.1.2 2 2 3 3 2 2
  rw [ite_eq_left (by decide), Fin.sum_univ_four] at v
  simp (disch := decide +kernel) only [h.1.eq_zero, z, t, mul_zero, zero_add] at v
  exact zero_ne_one v

set_option maxHeartbeats 2000000 in
theorem fix : ∃ g : Gauge, UnitalGauge 0 g ∧ Fixed (gauge g F) := by
  have h6 : F 1 2 2 3 2 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h12 : F 1 3 3 0 3 1 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h19 : F 2 1 3 2 2 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h33 : F 2 2 2 3 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h34 : F 2 2 3 0 3 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h36 : F 2 2 3 2 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h37 := corner_ne h
  have h44 : F 2 3 2 1 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h48 := offDiagonal_ne h
  have h58 : F 3 1 2 2 3 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h80 : F 3 3 1 1 0 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h83 : F 3 3 2 1 2 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  let g := changeBasis
    (Units.mk0 _ h6) (Units.mk0 _ h12) (Units.mk0 _ h19) (Units.mk0 _ h33)
    (Units.mk0 _ h34) (Units.mk0 _ h36) (Units.mk0 _ h37) (Units.mk0 _ h44)
    (Units.mk0 _ h48) (Units.mk0 _ h58) (Units.mk0 _ h80) (Units.mk0 _ h83)
  refine ⟨g, fun s => by fin_cases s <;> exact ⟨rfl,rfl⟩, ?_⟩
  constructor <;>
    simp only [g, changeBasis, FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, Units.val_mk0] <;> field_simp


end CatLib.RepD10.Symbols
