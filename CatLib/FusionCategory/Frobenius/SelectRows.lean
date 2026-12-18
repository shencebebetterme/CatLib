/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:29:15 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Extracting a nonzero integral determinant from independent columns -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.PrimeOrbit
open Module
open scoped Classical

theorem select_rows {U : Type*} [Fintype U] {k : ℕ} (M : U → Fin k → ℤ)
    (indep : LinearIndependent ℚ (fun j i => (M i j : ℚ))) :
    ∃ a : Fin k → U, (Matrix.of (fun i j => M (a i) j)).det ≠ 0 := by
  let A : Matrix U (Fin k) ℚ := Matrix.of (fun i j => (M i j : ℚ))
  have rank : A.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card (show LinearIndependent ℚ A.col from indep)]
    exact Fintype.card_fin k
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' ℚ A.row
  let := Fintype.ofInjective a inj
  have card : Fintype.card J = k := by
    rw [← finrank_span_eq_card li,span,← A.rank_eq_finrank_span_row]
    exact rank
  let e := (Fintype.equivFinOfCardEq card).symm
  let D := Matrix.of (fun i j => M (a (e i)) j)
  have h : LinearIndependent ℚ (D.map (fun x => (x : ℚ))).row := li.comp e e.injective
  have unit := Matrix.linearIndependent_row_iff_isUnit.mp h
  refine ⟨a ∘ e,fun eq => ?_⟩
  have nz := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  exact nz (by rw [← Int.cast_det,show D.det = 0 from eq,Int.cast_zero])

end CatLib.Frobenius.Tower.PrimeOrbit
