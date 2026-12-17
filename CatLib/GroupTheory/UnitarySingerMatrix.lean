/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:21:46 +08:00
-/
module

public import CatLib.GroupTheory.UnitarySingerTrace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Unitary matrices for multiplication by norm-one elements

The coordinate formula for a Hermitian pairing is used to compute
the adjoint times the multiplication matrix directly from its columns.
-/

public section
namespace CatLib.Unitary
open Module Algebra Matrix
open scoped Matrix

variable {F : Type*} [Field F] [StarRing F]

/-- A Hermitian pairing is the ordinary Hermitian dot product in an orthonormal basis. -/
theorem pairing_eq_sum_of_orthonormal {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] [DecidableEq ι] (B : V → V → F)
    (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (smul : ∀ x y (a : F), B x (a • y) = a * B x y)
    (herm : ∀ x y, B y x = star (B x y))
    (b : Basis ι F V) (orth : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (x y : V) : B x y = ∑ i, star (b.repr x i) * b.repr y i := by
  have expand (v w : V) : B v w = ∑ i, b.repr w i * B v (b i) := by
    let L : V →ₗ[F] F := {
      toFun := B v
      map_add' := add v
      map_smul' a t := smul v t a }
    calc
      _ = L (∑ i, b.repr w i • b i) := by rw [b.sum_repr]; rfl
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]; rfl
  have coord (i : ι) : B (b i) x = b.repr x i := by
    rw [expand]
    simp [orth]
  rw [expand]
  exact Finset.sum_congr rfl fun i _ => by rw [herm (b i) x, coord, mul_comm]

/-- A multiplier of norm one acts by a unitary matrix for the trace basis. -/
theorem leftMulMatrix_unitary {E : Type*} [Field E] [Algebra F E] {Q d : ℕ}
    (herm : ∀ x y : E, singerPair F Q d y x = star (singerPair F Q d x y))
    (b : Basis (Fin d) F E)
    (orth : ∀ i j, singerPair F Q d (b i) (b j) = if i = j then 1 else 0)
    {t : E} (unit : t^(Q^d) * t = 1) :
    (leftMulMatrix b t)ᴴ * leftMulMatrix b t = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← orth, ← singerPair_isometry unit,
    pairing_eq_sum_of_orthonormal _ singerPair_add singerPair_smul herm b orth]
  simp only [conjTranspose_apply, leftMulMatrix_eq_repr_mul]

end CatLib.Unitary
