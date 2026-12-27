/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! # Congruence of matrices on different finite index types

A rectangular coordinate change with a two-sided inverse can be factored
into a relabelling and a square matrix with unit determinant.
-/

@[expose] public section
namespace Matrix

open scoped Matrix

variable {R : Type*} [CommRing R]
variable {m n l m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype l] [DecidableEq l] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- `B` is congruent to `A`: `B = Pᵀ A P` for a matrix `P` with a two-sided inverse; the index
types may differ. -/
def Congruent (A : Matrix m m R) (B : Matrix n n R) : Prop :=
  ∃ (P : Matrix m n R) (Q : Matrix n m R), P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * A * P = B

namespace Congruent

/-- Every matrix is congruent to itself. -/
theorem refl (A : Matrix m m R) : Congruent A A :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- Congruence is symmetric. -/
theorem symm {A : Matrix m m R} {B : Matrix n n R} (h : Congruent A B) :
    Congruent B A := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  refine ⟨Q, P, hQP, hPQ, ?_⟩
  calc Qᵀ * (Pᵀ * A * P) * Q = (P * Q)ᵀ * A * (P * Q) := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = A := by simp [hPQ]

/-- Congruence is transitive. -/
theorem trans {A : Matrix m m R} {B : Matrix n n R} {C : Matrix l l R} (h : Congruent A B)
    (h' : Congruent B C) : Congruent A C := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  obtain ⟨P', Q', hPQ', hQP', rfl⟩ := h'
  refine ⟨P * P', Q' * Q, ?_, ?_, by simp only [transpose_mul, Matrix.mul_assoc]⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', hPQ', Matrix.one_mul, hPQ]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul, hQP']

/-- A change of basis by a square matrix with unit determinant is a congruence. -/
theorem of_isUnit_det (A : Matrix m m R) {P : Matrix m m R} (hP : IsUnit P.det) :
    Congruent A (Pᵀ * A * P) :=
  ⟨P, P⁻¹, mul_nonsing_inv P hP, nonsing_inv_mul P hP, rfl⟩

/-- Re-indexing is a congruence. -/
theorem of_equiv (A : Matrix m m R) (e : n ≃ m) : Congruent A (A.submatrix e e) := by
  refine ⟨(1 : Matrix m m R).submatrix id e, (1 : Matrix m m R).submatrix e id, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  · rw [← submatrix_mul _ _ e id e Function.bijective_id, Matrix.one_mul, submatrix_one_equiv]
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, submatrix_apply, ite_mul, mul_ite]

/-- Congruent blocks give congruent block diagonal matrices. -/
theorem fromBlocks {A : Matrix m m R} {B : Matrix n n R} {A' : Matrix m' m' R}
    {B' : Matrix n' n' R} (h : Congruent A A') (h' : Congruent B B') :
    Congruent (Matrix.fromBlocks A 0 0 B) (Matrix.fromBlocks A' 0 0 B') := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  obtain ⟨P', Q', hPQ', hQP', rfl⟩ := h'
  refine ⟨Matrix.fromBlocks P 0 0 P', Matrix.fromBlocks Q 0 0 Q', ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply, hPQ, hPQ']
  · simp [fromBlocks_multiply, hQP, hQP']
  · simp [fromBlocks_transpose, fromBlocks_multiply]

end Congruent

/-- Congruent matrices admit a square change of coordinates with unit determinant, after
relabelling. -/
theorem Congruent.exists_equiv [Nontrivial R] {A : Matrix m m R} {B : Matrix n n R}
    (h : Congruent A B) :
    ∃ (e : m ≃ n) (M : Matrix m m R), IsUnit M.det ∧ B.submatrix e e = M * A * Mᵀ := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  let e : m ≃ n := Fintype.equivOfCardEq <| by
    simpa using (Matrix.toLin'OfInv hQP hPQ).finrank_eq.symm
  refine ⟨e, (P.submatrix id e)ᵀ, ?_, ?_⟩
  · rw [det_transpose]
    refine IsUnit.of_mul_eq_one (Q.submatrix e id).det ?_
    rw [← det_mul, submatrix_mul_equiv, hPQ, submatrix_id_id, det_one]
  · rw [transpose_transpose, submatrix_mul _ _ e id e Function.bijective_id,
      submatrix_mul _ _ e id id Function.bijective_id, ← transpose_submatrix, submatrix_id_id]

/-- Congruent integer matrices have determinants with the same absolute value. -/
theorem Congruent.natAbs_det_eq {A : Matrix m m ℤ} {B : Matrix n n ℤ}
    (h : Congruent A B) : B.det.natAbs = A.det.natAbs := by
  obtain ⟨e, M, hM, he⟩ := Congruent.exists_equiv h
  rw [← det_submatrix_equiv_self e, he, det_mul, det_mul, det_transpose, Int.natAbs_mul,
    Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hM, one_mul, mul_one]

end Matrix
