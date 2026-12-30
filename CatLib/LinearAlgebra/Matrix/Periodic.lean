/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:38:41 +08:00
-/
module

public import CatLib.LinearAlgebra.FiniteOrderSpectrum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A change of basis for a finite-order matrix -/

@[expose] public section
namespace CatLib
open Matrix Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- A periodic matrix has a full set of row eigenvectors.
No inner product or normality hypothesis is required. -/
theorem periodic_matrix_basis (T : Matrix ι ι k) (period : T ^ N = 1) :
    ∃ (A : (Matrix ι ι k)ˣ) (z : ι → k), (∀ i, z i ^ N = 1) ∧
      A.val * T = diagonal z * A.val := by
  have e : (Matrix.toLin' Tᵀ) ^ N = 1 := by
    rw [← Matrix.toLin'_pow,← Matrix.transpose_pow,period,
      Matrix.transpose_one,Matrix.toLin'_one]
    rfl
  obtain ⟨b,v,hb,hv,_⟩ := finite_order_trace_basis _ e
  let f := Fintype.equivFinOfCardEq (Module.finrank_pi k (ι := ι)).symm
  let Q : Matrix ι ι k := Matrix.of (fun i => b (f i))
  have unit : IsUnit Q :=
    Matrix.linearIndependent_row_iff_isUnit.mp (b.linearIndependent.comp f f.injective)
  refine ⟨unit.unit,v ∘ f,fun i => hv (f i),?_⟩
  ext i j
  rw [diagonal_mul]
  have h := (hb (f i)).apply_eq_smul
  rw [Matrix.toLin'_apply,Matrix.mulVec_transpose] at h
  exact congrFun h j

end CatLib
