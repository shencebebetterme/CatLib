/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:19:46 +08:00
-/
module

public import CatLib.LieTheory.SolvableTrace
public import Mathlib.Algebra.Lie.CartanCriterion

/-! # The trace criterion for reductivity and the Killing orthogonal of the derived ideal -/

@[expose] public section
namespace CatLib.LieTheory

open LieAlgebra LieModule
open scoped TensorProduct

variable (K L M : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
  [LieModule K L M] [FiniteDimensional K M]

/-- Solvability of an ideal survives scalar extension, since the derived
series of the extended ideal is the extension of the original series. -/
theorem solvableIdeal_baseChange {R G : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    (I : LieIdeal R G) [IsSolvable I] (A : Type*) [CommRing A] [Algebra R A] :
    IsSolvable (I.baseChange A) := by
  obtain ⟨n, hn⟩ := (isSolvable_iff R I).mp inferInstance
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  refine (isSolvable_iff A _).mpr ⟨n, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_baseChange, hn,
    LieSubmodule.baseChange_bot]

/-- Every trace form annihilates [L,rad L] in characteristic zero.
Pass to an algebraic closure to obtain triangularizability, then descend the trace. -/
theorem traceForm_radical_bracket (x : L) (y : radical K L) (z : L) :
    traceForm K L M ⁅x, (y : L)⁆ z = 0 := by
  let A := AlgebraicClosure K
  let I := (radical K L).baseChange A
  have : IsSolvable I := solvableIdeal_baseChange (radical K L) A
  have hy : (1 : A) ⊗ₜ[K] (y : L) ∈ I :=
    Submodule.tmul_mem_baseChange_of_mem 1 y.property
  have h := traceForm_solvableIdeal_bracket A (A ⊗[K] L) (A ⊗[K] M) I
    (1 ⊗ₜ[K] x) ⟨_, hy⟩ (1 ⊗ₜ[K] z)
  apply (algebraMap K A).injective
  rw [map_zero, traceForm_apply_apply, ← LinearMap.trace_baseChange, LinearMap.baseChange_comp,
    ← toEnd_baseChange, ← toEnd_baseChange]
  simpa only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, traceForm_apply_apply] using h

/-- Kirillov 5.48. A nondegenerate trace form forces the radical to be central. -/
theorem hasCentralRadical_of_nondegenerate_traceForm
    (h : (traceForm K L M).Nondegenerate) : HasCentralRadical K L := by
  apply hasCentralRadical_of_radical_le
  intro y hy
  rw [mem_maxTrivSubmodule]
  exact fun x => h.1 _ (traceForm_radical_bracket K L M x ⟨y, hy⟩)

/-- The radical is exactly the Killing orthogonal of the derived ideal.
One inclusion follows by invariance and trace vanishing. For the reverse
inclusion, apply Cartan's criterion to the orthogonal ideal itself. -/
theorem radical_eq_killingCompl_derived :
    radical K L = LieIdeal.killingCompl K L (derivedSeries K L 1) := by
  apply le_antisymm
  · have der : derivedSeries K L 1 ≤ LieIdeal.killingCompl K L (radical K L) := by
      change ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ _
      rw [LieSubmodule.lie_le_iff]
      intro x _ y _
      rw [LieIdeal.mem_killingCompl]
      intro z hz
      rw [traceForm_comm, traceForm_apply_lie_apply, traceForm_comm]
      exact traceForm_radical_bracket K L L y ⟨z, hz⟩ x
    intro z hz
    rw [LieIdeal.mem_killingCompl]
    intro w hw
    rw [traceForm_comm]
    exact (LieIdeal.mem_killingCompl K L _).mp (der hw) z hz
  · rw [← LieIdeal.solvable_iff_le_radical]
    apply LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero
    intro x hx y hy
    rw [traceForm_comm]
    exact (LieIdeal.mem_killingCompl K L _).mp hx y
      (LieSubmodule.mono_lie (le_top) (le_top) hy)

/-- Kirillov 5.52. Cartan's criterion in both directions. -/
theorem isSolvable_iff_killingForm_apply_lie_eq_zero :
    IsSolvable L ↔ ∀ x, ∀ y ∈ derivedSeries K L 1, killingForm K L x y = 0 := by
  refine ⟨fun h x y hy => ?_, isSolvable_of_killingForm_apply_lie_eq_zero⟩
  have hx : x ∈ LieIdeal.killingCompl K L (derivedSeries K L 1) := by
    rw [← radical_eq_killingCompl_derived, radical_eq_top_of_isSolvable]
    exact LieSubmodule.mem_top _
  rw [traceForm_comm]
  exact (LieIdeal.mem_killingCompl K L _).mp hx y hy

end CatLib.LieTheory
