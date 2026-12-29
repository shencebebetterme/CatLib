/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:01:34 +08:00
-/
module

public import CatLib.Models.RepD14.Support
public import CatLib.FusionCategory.Matrix.TwoRows

/-! # A marked invariant for the dihedral rule of order fourteen

The phase is a ratio of three recouplings in one-dimensional blocks.
To put the associators in normal form, fix twenty-three entries from
such blocks and the unit entry in a two-row block. The latter is
nonzero by the pentagon involving the sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD14.Symbols
open FSymbol FusionMat

/-- A gauge invariant for a specified first doublet. -/
def phase (F : Table) : ℂ := F 2 3 2 4 4 4 * F 2 2 2 4 3 3 / F 4 2 4 0 4 4

theorem phase_gauge (F : Table) (g : Gauge) : phase (gauge g F) = phase F := by
  simp only [phase, FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val]
  have := (g 2 3 4).ne_zero
  have := (g 4 2 4).ne_zero
  have := (g 3 2 4).ne_zero
  have := (g 2 4 4).ne_zero
  have := (g 2 2 3).ne_zero
  have := (g 4 4 0).ne_zero
  field_simp

structure Fixed (F : Table) : Prop where
  f122120 : F 1 2 2 1 2 0 = 1
  f124323 : F 1 2 4 3 2 3 = 1
  f143242 : F 1 4 3 2 4 2 = 1
  f211220 : F 2 1 1 2 2 0 = 1
  f212022 : F 2 1 2 0 2 2 = 1
  f222433 : F 2 2 2 4 3 3 = 1
  f223032 : F 2 2 3 0 3 2 = 1
  f223132 : F 2 2 3 1 3 2 = 1
  f223302 : F 2 2 3 3 0 2 = 1
  f223434 : F 2 2 3 4 3 4 = 1
  f224334 : F 2 2 4 3 3 4 = 1
  f232022 : F 2 3 2 0 2 2 = 1
  f233424 : F 2 3 3 4 2 4 = 1
  f234243 : F 2 3 4 2 4 3 = 1
  f234423 : F 2 3 4 4 2 3 = 1
  f243243 : F 2 4 3 2 4 3 = 1
  f244042 : F 2 4 4 0 4 2 = 1
  f244142 : F 2 4 4 1 4 2 = 1
  f312232 : F 3 1 2 2 3 2 = 1
  f343033 : F 3 4 3 0 3 3 = 1
  f412442 : F 4 1 2 4 4 2 = 1
  f424044 : F 4 2 4 0 4 4 = 1
  f434233 : F 4 3 4 2 3 3 = 1
  f444322 : F 4 4 4 3 2 2 = 1

private def changeBasis
    (b6 b10 b23 b28 b29 b48 b49 b50 : ℂˣ)
    (b51 b55 b57 b64 b76 b79 b81 b92 : ℂˣ)
    (b95 b96 b103 b163 b178 b197 b218 b240 : ℂˣ) : Gauge
  | 1,1,0 => b28
  | 1,2,2 => b29
  | 1,3,3 => b10 * b29
  | 1,4,4 => b23⁻¹ * b29
  | 2,2,0 => b51⁻¹ * b55⁻¹ * b76⁻¹
  | 2,2,1 => b6⁻¹ * b29⁻¹ * b51⁻¹ * b55⁻¹ * b76⁻¹
  | 2,2,3 => b55⁻¹ * b76⁻¹
  | 2,3,4 => b81
  | 2,4,3 => b55⁻¹ * b57 * b76⁻¹
  | 3,1,3 => b29 * b103⁻¹
  | 3,2,2 => b64
  | 3,2,4 => b48⁻¹ * b81
  | 3,3,0 => b49⁻¹ * b51⁻¹
  | 3,3,1 => b6⁻¹ * b29⁻¹ * b50⁻¹ * b51⁻¹
  | 3,3,4 => b76 * b81
  | 3,4,2 => b92⁻¹ * b218⁻¹
  | 4,1,4 => b29 * b178⁻¹
  | 4,2,3 => b55⁻¹ * b57 * b76⁻¹ * b240
  | 4,2,4 => b197⁻¹
  | 4,3,2 => b92⁻¹ * b163
  | 4,3,3 => b163
  | 4,4,0 => b51⁻¹ * b55⁻¹ * b76⁻¹ * b79⁻¹ * b81⁻¹ * b95⁻¹
  | 4,4,1 => b6⁻¹ * b29⁻¹ * b51⁻¹ * b55⁻¹ * b76⁻¹ * b79⁻¹ * b81⁻¹ * b96⁻¹
  | 4,4,2 => b79⁻¹ * b81⁻¹
  | _,_,_ => 1

set_option maxHeartbeats 7000000 in
theorem fix {F G : Table} (h : Coherent N F G 0) :
    ∃ g : Gauge, UnitalGauge 0 g ∧ Fixed (gauge g F) := by
  have h6 : F 1 2 2 1 2 0 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h10 : F 1 2 4 3 2 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h23 : F 1 4 3 2 4 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h28 : F 2 1 1 2 2 0 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h29 : F 2 1 2 0 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h48 : F 2 2 2 4 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h49 : F 2 2 3 0 3 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h50 : F 2 2 3 1 3 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h51 := h.unit_entry_ne_of_two_rows 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h55 : F 2 2 3 4 3 4 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h57 : F 2 2 4 3 3 4 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h64 : F 2 3 2 0 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h76 : F 2 3 3 4 2 4 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h79 : F 2 3 4 2 4 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h81 : F 2 3 4 4 2 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h92 : F 2 4 3 2 4 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h95 : F 2 4 4 0 4 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h96 : F 2 4 4 1 4 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h103 : F 3 1 2 2 3 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h163 : F 3 4 3 0 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h178 : F 4 1 2 4 4 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h197 : F 4 2 4 0 4 4 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h218 : F 4 3 4 2 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have h240 : F 4 4 4 3 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  let g := changeBasis
    (Units.mk0 _ h6) (Units.mk0 _ h10) (Units.mk0 _ h23) (Units.mk0 _ h28)
    (Units.mk0 _ h29) (Units.mk0 _ h48) (Units.mk0 _ h49) (Units.mk0 _ h50)
    (Units.mk0 _ h51) (Units.mk0 _ h55) (Units.mk0 _ h57) (Units.mk0 _ h64)
    (Units.mk0 _ h76) (Units.mk0 _ h79) (Units.mk0 _ h81) (Units.mk0 _ h92)
    (Units.mk0 _ h95) (Units.mk0 _ h96) (Units.mk0 _ h103) (Units.mk0 _ h163)
    (Units.mk0 _ h178) (Units.mk0 _ h197) (Units.mk0 _ h218) (Units.mk0 _ h240)
  refine ⟨g, fun s => by fin_cases s <;> exact ⟨rfl,rfl⟩, ?_⟩
  constructor <;>
    simp only [g, changeBasis, FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, Units.val_mk0] <;> field_simp

end CatLib.RepD14.Symbols
