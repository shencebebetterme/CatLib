/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # The class equation of a fusion rule with integral Frobenius–Perron dimension -/

namespace ModularData

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {F : I → ℝ} {Fm : Z → I → ℕ}

omit [DecidableEq I] in
/-- The sum of the squares of the dimensions of the classes of the centre is the square of the
sum of the squares of the dimensions. -/
theorem sum_pushforward_sq
    (hF : ∀ x y, F x * F y = ∑ z, (N x y z : ℝ) * F z) (hFdual : ∀ x, F (dual x) = F x)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y) :
    ∑ z, (∑ x, (Fm z x : ℝ) * F x) ^ 2 = (∑ x, F x ^ 2) ^ 2 := by
  calc ∑ z, (∑ x, (Fm z x : ℝ) * F x) ^ 2
      = ∑ x, ∑ y, ((∑ z, Fm z x * Fm z y : ℕ) : ℝ) * (F x * F y) := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun z _ => by ring
    _ = ∑ x, ∑ t, ∑ u, (N (dual t) x u : ℝ) * (F x * (F u * F t)) := by
        refine sum_congr rfl fun x _ => ?_
        simp_rw [hFind x]
        push_cast
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [hF u t, mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ t, F x ^ 2 * F t ^ 2 := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
        have h := hF (dual t) x
        rw [hFdual] at h
        calc ∑ u, (N (dual t) x u : ℝ) * (F x * (F u * F t))
            = F x * F t * ∑ u, (N (dual t) x u : ℝ) * F u := by
              rw [mul_sum]
              exact sum_congr rfl fun u _ => by ring
          _ = F x ^ 2 * F t ^ 2 := by rw [← h]; ring
    _ = (∑ x, F x ^ 2) ^ 2 := by
        rw [sq, sum_mul_sum]

end ModularData
