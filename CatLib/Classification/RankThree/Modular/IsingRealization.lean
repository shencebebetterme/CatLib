/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:47:33 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.IsingIndicator
public import CatLib.Models.Ising.ChargeRibbon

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
  have h₂ : Ising.dimension 2 ^ 2 = 2 := by
    rw [Ising.dimension_spin]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.spin.trans h₂.symm) with eq | eq
  · exact ⟨false, by simp [spinSign, eq]⟩
  · exact ⟨true, by simp [spinSign, eq]⟩

/-- The joint S,T criterion in the Ising case. No fusion-table hypothesis
and no positivity assumption on the ribbon dimensions are necessary. -/
theorem realizable_iff_spin : D.IsRealizable ↔ z ^ 8 = -1 := by
  refine ⟨h.spin_twist_of_realizable, fun hz => ?_⟩
  obtain ⟨b,hb⟩ := h.exists_spin_sign
  let θ := (spinSign b 2 : ℂ) * z
  have hθ : θ ^ 8 = -1 := by
    rw [show θ = _ from rfl, mul_pow, hz]
    cases b <;> norm_num [spinSign]
  obtain ⟨X,r,f,_,hu,hs,ht⟩ := Ising.exists_signed_data θ hθ b
  let E := e.symm.trans f
  have u : E D.vacuum = fusionUnitClass ℂ := by rw [← h.unit]; simpa [E] using hu
  have s (i j : I) : r.sMatrix ℂ (E i) (E j) = D.S i j := by
    obtain ⟨p,rfl⟩ := e.surjective i
    obtain ⟨q,rfl⟩ := e.surjective j
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, hs, h.matrix, hb]
    cases b <;> fin_cases p <;> fin_cases q <;> norm_num [Ising.S,spinSign]
  have t (i : I) : twistScalar ℂ r (E i) = (↑(D.T i)⁻¹ : ℂ) := by
    obtain ⟨p,rfl⟩ := e.surjective i
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, ht]
    fin_cases p
    · simp [spinSign, h.unit, D.T_vacuum]
    · change (spinSign b 1 : ℂ) * (-1) = (↑(D.T (e 1))⁻¹ : ℂ)
      rw [h.fermion_twist]
      simp [spinSign]
    · cases b <;> simp [spinSign, θ]
  exact ⟨X.C, inferInstance, inferInstance, ⟨D.categorificationOfMatrices r E u s t⟩⟩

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
