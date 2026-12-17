/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:59:25 +08:00
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Basic.Real.Basic

/-! # The sign of the Killing form -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra Module

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- An invariant positive definite real form makes every adjoint operator skew.
In a basis orthogonal for the form, every diagonal entry of its square is nonpositive. -/
theorem killingForm_nonpos_of_invariant_posDef (B : LinearMap.BilinForm ℝ L)
    (hs : LinearMap.IsSymm B) (hI : B.lieInvariant L) (hp : ∀ x : L, x ≠ 0 → 0 < B x x)
    (x : L) : killingForm ℝ L x x ≤ 0 := by
  classical
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  obtain ⟨b, orth⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have coeff (y : L) (i : Fin (finrank ℝ L)) :
      B y (b i) = b.repr y i * B (b i) (b i) := by
    calc
      B y (b i) = ∑ j, b.repr y j * B (b j) (b i) := by
        simpa only [map_sum, map_smul, LinearMap.flip_apply, smul_eq_mul] using
          (congrArg ((LinearMap.flip B) (b i)) (b.sum_repr y)).symm
      _ = _ := Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [show B (b j) (b i) = 0 from orth hji, mul_zero])
        (by simp)
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_nonpos
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.repr (⁅x, ⁅x, b i⁆⁆) i ≤ 0
  have nn : 0 ≤ B ⁅x, b i⁆ ⁅x, b i⁆ := by
    by_cases hz : ⁅x, b i⁆ = 0
    · simp [hz]
    · exact (hp _ hz).le
  have neg := hI x ⁅x, b i⁆ (b i)
  rw [coeff] at neg
  exact nonpos_of_mul_nonpos_left (neg.trans_le (neg_nonpos.mpr nn)) (hp _ (b.ne_zero i))

/-- Kirillov 6.12. A finite-dimensional real Lie algebra with positive definite
Killing form is the zero algebra. -/
theorem subsingleton_of_posDef_killingForm
    (hp : ∀ x : L, x ≠ 0 → 0 < killingForm ℝ L x x) : Subsingleton L := by
  apply subsingleton_of_forall_eq 0
  intro x
  by_contra hx
  exact (hp x hx).not_ge (killingForm_nonpos_of_invariant_posDef (killingForm ℝ L)
    (LieModule.traceForm_isSymm ℝ L L) (LieModule.traceForm_lieInvariant ℝ L L) hp x)

end CatLib.LieTheory
