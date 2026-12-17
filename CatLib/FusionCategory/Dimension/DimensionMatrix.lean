/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.Order.Star.Int

/-! # Nonvanishing of the dimension Casimir in characteristic zero

Frobenius reciprocity makes dual multiplication the transpose of multiplication.
The integral Gram matrix obtained by summing over the nonunit simples and
adding the identity has nonzero determinant in every characteristic-zero field.
-/

@[expose] public section
namespace CatLib.FusionCenter
open Matrix
open scoped Matrix

theorem dimension_sum_ne_zero {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]
    (u : ι) (M : ι → Matrix ι ι ℤ) (d : ι → k) (v : ι → k) (hv : v ≠ 0)
    (hu : d u ^ 2 = 1)
    (left : ∀ i, (Int.castRingHom k).mapMatrix (M i) *ᵥ v = d i • v)
    (right : ∀ i, (Int.castRingHom k).mapMatrix (M i).transpose *ᵥ v = d i • v) :
    ∑ i, d i ^ 2 ≠ 0 := by
  let S := Finset.univ.erase u
  let A : Matrix ι ι ℤ := 1 + ∑ i ∈ S, M i * (M i).transpose
  have pos : A.PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum S (fun i _ => by
    simpa using Matrix.posSemidef_self_mul_conjTranspose (M i)))
  let φ := Int.castRingHom k
  have det : (φ.mapMatrix A).det ≠ 0 := by
    rw [← φ.map_det]
    change (A.det : k) ≠ 0
    exact_mod_cast pos.det_pos.ne'
  have term (i : ι) : φ.mapMatrix (M i * (M i).transpose) *ᵥ v = (d i)^2 • v := by
    rw [map_mul, ← mulVec_mulVec, right, mulVec_smul, left, smul_smul, pow_two]
  intro hz
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero det
  change φ.mapMatrix (1 + ∑ i ∈ S, M i * (M i).transpose) *ᵥ v = 0
  rw [map_add, map_one, map_sum, add_mulVec, one_mulVec, sum_mulVec]
  simp_rw [term]
  rw [← Finset.sum_smul]
  conv_lhs => lhs; rw [← one_smul k v]
  rw [← add_smul]
  have he := Finset.sum_erase_add (s := Finset.univ) (f := fun i => d i ^ 2) (Finset.mem_univ u)
  rw [hu, hz] at he
  rw [show (1 : k) + ∑ i ∈ S, d i^2 = 0 from (add_comm ..).trans he, zero_smul]

end CatLib.FusionCenter
