/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Scalar powers on invariant subspaces and quotients
-/

@[expose] public section
noncomputable section
namespace Matrix
variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Semiring R]
    {M : Matrix ι ι R} {N : Matrix κ κ R} {P : Matrix κ ι R} {Q : Matrix ι κ R}

/-- Powers on invariant subspaces and quotients can be computed through any intertwiner. -/
theorem intertwine_pow (h : P * M = N * P) (d : ℕ) : P * M ^ d = N ^ d * P := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- Scalar powers descend through a split surjective intertwiner. -/
theorem scalar_pow_quotient {k : Type*} [Monoid k] [DistribMulAction k R] [SMulCommClass k R R] [IsScalarTower k R R]
    (split : P * Q = 1) (h : P * M = N * P)
    {d : ℕ} {s : k} (hs : M ^ d = s • (1 : Matrix ι ι R)) :
    N ^ d = s • (1 : Matrix κ κ R) := by
  have e := intertwine_pow h d
  rw [hs, Matrix.mul_smul, Matrix.mul_one] at e
  rw [← Matrix.mul_one (N ^ d), ← split, ← Matrix.mul_assoc, ← e, Matrix.smul_mul]

/-- Scalar powers restrict through a split injective intertwiner. -/
theorem scalar_pow_subspace {k : Type*} [Monoid k] [DistribMulAction k R] [SMulCommClass k R R] [IsScalarTower k R R]
    (split : P * Q = 1) (h : M * Q = Q * N)
    {d : ℕ} {s : k} (hs : M ^ d = s • (1 : Matrix ι ι R)) :
    N ^ d = s • (1 : Matrix κ κ R) := by
  have e := intertwine_pow h.symm d
  rw [hs, Matrix.smul_mul, Matrix.one_mul] at e
  rw [← Matrix.one_mul (N ^ d), ← split, Matrix.mul_assoc, e, Matrix.mul_smul]

theorem intertwine_right_inv {M' : Matrix ι ι R} {N' : Matrix κ κ R}
    (h : P * M = N * P) (hm : M * M' = 1) (hn : N' * N = 1) :
    P * M' = N' * P := by
  rw [← Matrix.one_mul (P * M'), ← hn, Matrix.mul_assoc, ← Matrix.mul_assoc N, ← h, Matrix.mul_assoc P, hm, Matrix.mul_one]

/-- Tests for independence can be arbitrary functions of the state. -/
theorem injective_of_mulVec_eq {k α V : Type*} [Field k] [Fintype α]
    [DecidableEq α] {M : Matrix α α k} (hm : M.det ≠ 0) {L : (α → k) → V}
    {F : V → (α → k)} (he : ∀ x, F (L x) = M *ᵥ x) : Function.Injective L := by
  intro x y h
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr hm.isUnit)
  rw [← he, ← he, h]

end Matrix
