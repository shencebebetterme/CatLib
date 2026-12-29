/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:47:33 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.IsingMatrices

/-! # Joint realizability of Ising modular data

The spin test suffices for both signs of its dimension. Changing that
sign also changes the twist, so the choice of the positive reference
model must compensate for it.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum.IsingVacuumRow
open CategoryTheory FusionCenter
open Ising (spinSign)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : ModularDatum ℂ I}
  {e : Fin 3 ≃ I} (h : D.IsingVacuumRow e)
local notation "x" => e 2
local notation "d" => D.S D.vacuum x
local notation "z" => Units.val ((D.T x)⁻¹)

include h

/-- The sign of the spin dimension selects the ribbon structure. -/
theorem exists_spin_sign :
    ∃ b : Bool, d = (spinSign b 2 : ℂ) * Ising.dimension 2 := by
  exact ising_spin_sign h.spin

/-- The joint S,T criterion in the Ising case. No fusion-table hypothesis
and no positivity assumption on the ribbon dimensions are necessary. -/
theorem realizable_iff_spin : D.IsRealizable ↔ z ^ 8 = -1 := by
  refine ⟨h.spin_twist_of_realizable, fun hz => ?_⟩
  have h₁ : D.S (e 0) (e 1) = 1 := h.unit ▸ h.fermion
  have h₂ : D.S (e 0) (e 2) ^ 2 = 2 := h.unit ▸ h.spin
  rw [D.realizable_iff_joint, ← h.unit, jointRealizable_ising_iff e h₁ h₂]
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · rw [h.unit]
    exact h.matrix i j
  · rw [h.unit, D.T_vacuum, Units.val_one]
  · apply inv_injective
    rw [← Units.val_inv_eq_inv_val, h.fermion_twist, inv_neg, inv_one]
  · apply inv_injective
    rw [← inv_pow, ← Units.val_inv_eq_inv_val, hz, inv_neg, inv_one]

/-- The degree-two spin indicator is a complete test in this family. -/
theorem realizable_iff_indicator :
    D.IsRealizable ↔ D.indicator 2 x ^ 2 = 1 :=
  h.realizable_iff_spin.trans h.spin_indicator_sq_iff.symm

/-- Equivalently, the spin twist is primitive of order sixteen. -/
theorem realizable_iff_primitive : D.IsRealizable ↔ IsPrimitiveRoot z 16 := by
  rw [h.realizable_iff_spin]
  refine ⟨fun hz => Ising.Charge.primitive ⟨z,hz⟩, fun hz => ?_⟩
  have hs : (z ^ 8) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  exact (sq_eq_one_iff.mp hs).resolve_left
    (hz.pow_ne_one_of_pos_of_lt (by decide : 8 ≠ 0) (by decide))

end CatLib.ModularDatum.IsingVacuumRow
