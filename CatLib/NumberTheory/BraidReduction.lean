/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:23:53 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Rigidity of the braid relation at scalar reductions

If `X Y X = Y X Y` and both matrices reduce to the same nonzero scalar,
then `X = Y` over the original domain. The linear operator on the difference
reduces to multiplication by the square of the scalar.
-/

@[expose] public section
namespace CatLib
open Matrix

variable {I R K : Type*} [DecidableEq I] [Fintype I] [CommRing R] [CommRing K]

/-- Matrix of the operator `E ↦ E Y X - Y E X + Y X E` on pairs of indices. -/
def braidDifference (X Y : Matrix I I R) : Matrix (I × I) (I × I) R :=
  Matrix.of fun i j => (1 : Matrix I I R) i.1 j.1 * (Y * X) j.2 i.2 -
    Y i.1 j.1 * X j.2 i.2 + (Y * X) i.1 j.1 * (1 : Matrix I I R) j.2 i.2

theorem braidDifference_apply (X Y E : Matrix I I R) (i j : I) :
    (braidDifference X Y *ᵥ fun a => E a.1 a.2) (i,j) =
      (E * (Y * X) - Y * E * X + Y * X * E) i j := by
  simp only [braidDifference, mulVec, dotProduct, of_apply, Fintype.sum_prod_type,
    add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.add_apply]
  simp only [one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  congr 2
  · simp [mul_comm]
  · rw [Finset.sum_comm]
    simp [mul_comm, mul_left_comm]

theorem braidDifference_map (f : R →+* K) (X Y : Matrix I I R) :
    f.mapMatrix (braidDifference X Y) = braidDifference (f.mapMatrix X) (f.mapMatrix Y) := by
  ext i j
  simp [braidDifference, Matrix.mul_apply, Matrix.one_apply, apply_ite f]

theorem braidDifference_scalar (t : R) :
    braidDifference (t • (1 : Matrix I I R)) (t • 1) = t^2 • 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k <;> by_cases e : j = l <;>
    simp [braidDifference, one_apply, h, e,
      Ne.symm, pow_two]

/-- A braid pair specializing to `t • 1` for `t ≠ 0` is constant in an integral domain. -/
theorem eq_of_braid_of_scalar_reduction [IsDomain R] [IsDomain K]
    (f : R →+* K) (X Y : Matrix I I R) (braid : X * Y * X = Y * X * Y)
    {t : K} (ht : t ≠ 0) (hx : f.mapMatrix X = t • 1) (hy : f.mapMatrix Y = t • 1) :
    X = Y := by
  have hd : (braidDifference X Y).det ≠ 0 := by
    refine ne_zero_of_map (f := f) ?_
    rw [RingHom.map_det, braidDifference_map, hx, hy, braidDifference_scalar, det_smul, det_one]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht)) one_ne_zero
  have h : (fun a : I × I => (X - Y) a.1 a.2) = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    rw [mulVec_zero]
    funext ⟨i,j⟩
    rw [braidDifference_apply]
    simp only [sub_mul, mul_sub, ← mul_assoc, braid]
    simp
  exact sub_eq_zero.mp (Matrix.ext fun i j => congrFun h (i,j))

/-- For `A⁴ = d • 1`, conjugation by `A` can be cleared of denominators.
If `X` reduces to the identity, its braid relation with `A X A⁻¹` forces
`X A = A X` whenever `d` survives reduction. -/
theorem commute_of_braid_of_reduction [IsDomain R] [IsDomain K]
    (f : R →+* K) (A X : Matrix I I R) {d : R} (hd : f d ≠ 0) (ha : A^4 = d • 1)
    (hx : f.mapMatrix X = 1)
    (braid : (d • X) * (A * X * A^3) * (d • X) = A * X * A^3 * (d • X) * (A * X * A^3)) :
    X * A = A * X := by
  have sm (B : Matrix I I R) : f.mapMatrix (d • B) = f d • f.mapMatrix B := by
    ext i j
    simp
  have e := eq_of_braid_of_scalar_reduction f _ _ braid hd ((sm X).trans (by rw [hx]))
    (by rw [map_mul, map_mul, hx, mul_one, map_pow, ← pow_succ', ← map_pow, ha, sm, map_one])
  have H := congrArg (· * A) e
  rw [smul_mul_assoc, mul_assoc (A * X), ← pow_succ, ha, mul_smul_comm, mul_one] at H
  exact Matrix.ext fun i j => mul_left_cancel₀ (ne_zero_of_map hd) (congrArg (· i j) H)

end CatLib
