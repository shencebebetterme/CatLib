/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:51:58 +08:00
-/
module

public import CatLib.LieTheory.OneParameter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! # The exponential of a coordinate rotation -/

@[expose] public section
namespace CatLib.LieTheory
open NormedSpace Real

/-- Rodrigues' exponential formula for a generator satisfying J³ = −J. -/
theorem rotation_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (J : B) (h : J ^ 3 = -J) (t : ℝ) :
    NormedSpace.exp (t • J) = 1 + sin t • J + (1 - cos t) • J^2 := by
  let f := fun s : ℝ => (1 : B) + sin s • J + (1 - cos s) • J^2
  have h₀ : f 0 = 1 := by simp [f]
  have h₂ : J ^ 2 * J = -J := by rwa [← pow_succ]
  have h₃ : J * J ^ 2 = -J := by rwa [← pow_succ']
  have h₄ : J ^ 2 * J ^ 2 = -(J ^ 2) := by
    rw [show J^2 * J^2 = (J^2 * J) * J by simp [pow_two, mul_assoc],h₂,neg_mul,← pow_two]
  have ha (x y : ℝ) : f (x+y) = f x * f y := by
    simp only [f, sin_add, cos_add, mul_add, add_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, h₂, h₃, h₄, ← pow_two]
    module
  have hd : HasDerivAt f J 0 := by
    have h₁ := ((hasDerivAt_const (0:ℝ) (1:B)).add ((hasDerivAt_sin 0).smul_const J)).add
      (((hasDerivAt_cos 0).const_sub 1).smul_const (J^2))
    simp at h₁
    exact h₁
  exact (oneParameter_eq_exp f J h₀ ha hd t).symm

set_option maxHeartbeats 1400000 in
open scoped Matrix.Norms.Operator in
/-- Coordinate order x, y, z with the positive right-hand orientation. -/
theorem coordinate_rotations (t : ℝ) :
    let Jx : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
    let Jy : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
    let Jz : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
    NormedSpace.exp (t • Jx) = !![1,0,0; 0,cos t,-sin t; 0,sin t,cos t] ∧
    NormedSpace.exp (t • Jy) = !![cos t,0,sin t; 0,1,0; -sin t,0,cos t] ∧
    NormedSpace.exp (t • Jz) = !![cos t,-sin t,0; sin t,cos t,0; 0,0,1] := by
  intro Jx Jy Jz
  refine ⟨(rotation_exp Jx ?_ t).trans ?_, (rotation_exp Jy ?_ t).trans ?_,
    (rotation_exp Jz ?_ t).trans ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Jx, Jy, Jz, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, pow_succ]

end CatLib.LieTheory
