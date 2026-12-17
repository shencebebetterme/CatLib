/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:38:23 +08:00
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-! # Laurent vector fields and the polarization cocycle -/

@[expose] public section
namespace CatLib.ConformalBlocks

/-- The Witt generator `−t^(m+1) d/dt` acting on the Laurent polynomial modes. -/
noncomputable def wittMode (m : ℤ) : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) :=
  Finsupp.lsum ℚ (fun i : ℤ ↦ -(i : ℚ) • Finsupp.lsingle (i+m))

theorem wittMode_single (m i : ℤ) (a : ℚ) :
    wittMode m (Finsupp.single i a) = Finsupp.single (i+m) (-(i:ℚ)*a) := by
  rw [wittMode, Finsupp.lsum_single]
  simp

/-- The commutator of two polynomial vector fields realizes the centerless
part of the Virasoro relations. -/
theorem wittMode_commutator (m n : ℤ) :
    (wittMode m).comp (wittMode n) - (wittMode n).comp (wittMode m) =
      ((m : ℚ) - n) • wittMode (m+n) := by
  apply Finsupp.lhom_ext
  intro i a
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, wittMode_single, LinearMap.smul_apply]
  rw [show i+n+m = i+(m+n) by omega, show i+m+n = i+(m+n) by omega,
    ← Finsupp.single_sub, Finsupp.smul_single]
  congr 1
  push_cast
  simp only [smul_eq_mul]
  ring

/-- Multiplication of a Laurent polynomial by the coordinate monomial t^r. -/
noncomputable def laurentShift (r : ℤ) : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) :=
  Finsupp.lsum ℚ (fun i : ℤ ↦ Finsupp.lsingle (i+r))

theorem laurentShift_single (r i : ℤ) (a : ℚ) :
    laurentShift r (Finsupp.single i a) = Finsupp.single (i+r) a :=
  Finsupp.lsum_single ℚ _ i a

/-- Lie derivative of a Laurent current coefficient, in commutator form.
This verifies the local mode law for all polynomial inputs by linearity. -/
theorem wittMode_commutator_shift (m r : ℤ) :
    (wittMode m).comp (laurentShift r) - (laurentShift r).comp (wittMode m) =
      (-(r:ℚ)) • laurentShift (m+r) := by
  apply Finsupp.lhom_ext
  intro i a
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, wittMode_single,
    laurentShift_single, LinearMap.smul_apply, Finsupp.smul_single]
  rw [show i+r+m = i+(m+r) by omega, show i+m+r = i+(m+r) by omega, ← Finsupp.single_sub]
  congr 1
  push_cast
  simp only [smul_eq_mul]
  ring

private theorem sum_indices (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℚ) = n * (n-1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The polarization trace on the modes crossing the lattice in a shift by m:
the outward coefficient is −j, and the return coefficient is −(j−m). -/
theorem witt_polarization_sum (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℚ) * ((j:ℚ)-m) = -((m:ℚ)^3 - m) / 6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    simp_rw [show ∀ j : ℕ, (j : ℚ) * (j - (m+1)) = j*(j-m)-j by intro j; ring]
    rw [Finset.sum_sub_distrib, ih, sum_indices]
    ring

/-- The finite crossing blocks for opposite Laurent modes give central charge
−2 in the Virasoro normalization (m³−m)/12. The opposite block product
vanishes because the positive mode never moves a regular term below zero. -/
theorem witt_polarization_trace (m : ℕ) :
    Matrix.trace ((Matrix.diagonal fun j : Fin m ↦ -((j.val : ℚ)-m)) *
      (Matrix.diagonal fun j : Fin m ↦ -(j.val : ℚ))) =
      -2 * (((m:ℚ)^3 - m) / 12) := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [neg_mul_neg]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j:ℚ)-m)*j)]
  simp_rw [mul_comm (_ - _) _]
  rw [witt_polarization_sum]
  ring

end CatLib.ConformalBlocks
