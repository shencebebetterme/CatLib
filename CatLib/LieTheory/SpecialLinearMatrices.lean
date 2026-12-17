/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:50:51 +08:00
-/
module

public import CatLib.LieTheory.SpecialLinear
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Dimensions and real exponentials of special linear matrices -/

@[expose] public section

namespace CatLib.LieTheory

/-- The Lie algebra of traceless matrices on a nonempty finite index set has
codimension one over every field: trace sends a diagonal matrix unit to one. -/
theorem finrank_specialLinear {n K : Type*} [Field K] [Fintype n] [DecidableEq n] [Nonempty n] :
    Module.finrank K (LieAlgebra.SpecialLinear.sl n K) + 1 = Fintype.card n ^ 2 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have ht : Matrix.traceLinearMap n K K ≠ 0 := by
    intro h
    have hs := LinearMap.congr_fun h (Matrix.single i i (1 : K))
    change Matrix.trace (Matrix.single i i (1 : K)) = 0 at hs
    simp [Matrix.trace_single_eq_same] at hs
  change Module.finrank K (Matrix.traceLinearMap n K K).ker + 1 = _
  simpa [Module.finrank_matrix, pow_two] using Module.Dual.finrank_ker_add_one_of_ne_zero ht

/-- If `d` has distinct real entries and the diagonal matrix with entries `d` is
a real exponential, every entry is positive. Any logarithm commutes with this
matrix and hence must itself be diagonal. -/
theorem pos_of_exp_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : Function.Injective d) {A : Matrix n n ℝ}
    (he : NormedSpace.exp A = Matrix.diagonal d) (i : n) : 0 < d i := by
  have hc := (Commute.refl A).exp_right.eq
  rw [he] at hc
  have ha : A = Matrix.diagonal (Matrix.diag A) := by
    ext j k
    by_cases hjk : j = k
    · subst k
      simp
    · have h := congrFun (congrFun hc j) k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      rw [Matrix.diagonal_apply_ne _ hjk]
      rcases mul_eq_zero.mp (show A j k * (d k - d j) = 0 by linear_combination h) with hz | hz
      · exact hz
      · exact (hjk (hd (sub_eq_zero.mp hz)).symm).elim
  conv_lhs at he => rw [ha, Matrix.exp_diagonal]
  have h := congrFun (congrFun he i) i
  simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, ← Real.exp_eq_exp_ℝ] at h
  exact h ▸ Real.exp_pos _

/-- The determinant-one diagonal matrix with eigenvalues `-2` and `-1/2` admits
no real logarithm, even among unrestricted two-by-two real matrices. -/
theorem exists_specialLinear_not_exp :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      ∀ A : Matrix (Fin 2) (Fin 2) ℝ, NormedSpace.exp A ≠ (B : Matrix (Fin 2) (Fin 2) ℝ) := by
  let d : Fin 2 → ℝ := ![-2, -(1/2)]
  refine ⟨⟨Matrix.diagonal d, by norm_num [Matrix.det_fin_two, d]⟩, ?_⟩
  intro A h
  have hd : Function.Injective d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [d] at *
  have := pos_of_exp_eq_diagonal hd h 0
  norm_num [d] at this

end CatLib.LieTheory
