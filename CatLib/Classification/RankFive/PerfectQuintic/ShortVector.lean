/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:07:14 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicElevenNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-! # Trace comparison in the real eleventh cyclotomic lattice

For Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§14.2 (pp. 28–29), a short vector suffices. The five cyclotomic
generators have total squared length nine in the weighted inner
product. In integral orthonormal coordinates at least one of them is
therefore a signed basis element. This avoids recovering the exact
Perron reciprocal.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuintic

open Finset Matrix CyclotomicEleven
open scoped ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

local notation "M" => Matrix (Fin 5) (Fin 5)
local notation "φ" => (RingHom.mapMatrix (m := Fin 5) (Int.castRingHom ℂ))
local notation "Aut" => ℂ ≃ₐ[ℚ] ℂ

variable {ζ : ℂ} (h : IsPrimitiveRoot ζ 11)

private theorem weighted_orthogonal {X : M ℂ} {F : Fin 5 → ℂ}
    (rows : X * Xᵀ = diagonal F) (nz : ∀ i, F i ≠ 0) :
    Xᵀ * diagonal (fun i => (F i)⁻¹) * X = 1 := by
  rw [mul_eq_one_comm, ← Matrix.mul_assoc, rows, Matrix.diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ (nz _)]

include h in
private theorem weight_total {X : M ℂ} {W : M ℤ} {F : Fin 5 → ℂ}
    (rows : X * Xᵀ = diagonal F) (nz : ∀ i, F i ≠ 0)
    (recip : ∑ i, (F i)⁻¹ = 1) (changeBasis : X * φ W = conjugates ζ) :
    ∑ j, ∑ i, W i j ^ 2 = 9 := by
  let H := diagonal (fun i => (F i)⁻¹)
  let A := conjugates ζ
  have eq : (φ W)ᵀ * φ W = Aᵀ * H * A := by
    dsimp only [A, H]
    rw [← changeBasis, transpose_mul, Matrix.mul_assoc _ Xᵀ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Xᵀ * _), weighted_orthogonal rows nz, one_mul]
  have tr := congrArg Matrix.trace eq
  have diag (i : Fin 5) : (A * Aᵀ) i i = 9 := by
    simp only [A, Matrix.mul_apply, transpose_apply]
    conv_lhs => enter [2, k]; rw [conjugates_symm i k]
    rw [trace_pairing h, ite_eq_left rfl]
  have t : (Aᵀ * H * A).trace = 9 := by
    rw [trace_mul_cycle, trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, H, diagonal_mul, diag]
    rw [← sum_mul, recip, one_mul]
  rw [t] at tr
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, ← sq] at tr
  exact_mod_cast tr

private theorem find_column {W V : M ℤ} (inv : V * W = 1)
    (small : ∑ j, ∑ i, W i j ^ 2 = 9) :
    ∃ i j, W i j ^ 2 = 1 ∧ ∀ k, k ≠ i → W k j = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ∑ i, W i j ^ 2 ≤ 1 := by
    by_contra! f
    have b : ∑ _ : Fin 5, (2 : ℤ) ≤ ∑ j, ∑ i, W i j ^ 2 :=
      sum_le_sum (fun j _ => by have := f j; omega)
    rw [small] at b
    norm_num at b
  obtain ⟨i, hi⟩ : ∃ i, W i j ≠ 0 := by
    by_contra! z
    have impossible := congrArg (fun P : M ℤ => P j j) inv
    simp [Matrix.mul_apply, z] at impossible
  have lo : 1 ≤ W i j ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  rw [← add_sum_erase _ _ (mem_univ i)] at hj
  have a : 0 ≤ ∑ k ∈ univ.erase i, W k j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨i, j, by omega, fun k ne => ?_⟩
  have b : W k j ^ 2 ≤ ∑ t ∈ univ.erase i, W t j ^ 2 :=
    single_le_sum (fun t _ => sq_nonneg (W t j)) (mem_erase.mpr ⟨ne, mem_univ _⟩)
  exact by_contra fun n => by have := sq_pos_of_ne_zero n; omega

include h in
theorem short_column {X : M ℂ} {V : M ℤ} {F : Fin 5 → ℂ} {N : ℕ}
    (rows : X * Xᵀ = diagonal F) (nz : ∀ i, F i ≠ 0)
    (recip : ∑ i, (F i)⁻¹ = 1) (ratio : ∀ i j, IsIntegral ℤ (F i / F j))
    (norm : ∏ i, F i = (N : ℂ)) (odd : Odd N) (lt : N < 11 ^ 6)
    (rep : ∃ m : Fin 5 → ℤ, ∀ i, F i = ∑ j, (m j : ℂ) * conjugates ζ i j)
    (changeBasis : X = conjugates ζ * φ V) :
    ∃ j k, ∀ i, X i j ^ 2 = conjugates ζ i k ^ 2 := by
  have disc : (N : ℤ) = 11 ^ 4 * V.det ^ 2 := by
    have t := congrArg Matrix.det rows
    rw [det_diagonal, norm, det_mul, det_transpose, ← sq, changeBasis, det_mul, mul_pow,
      det_square h, ← RingHom.map_det, Int.coe_castRingHom] at t
    change (11 : ℂ) ^ 4 * (V.det : ℂ) ^ 2 = (N : ℂ) at t
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
    exact t.symm
  obtain ⟨m, hm⟩ := rep
  have unit : IsUnit V.det :=
    unit_of_small_norm h disc (by exact_mod_cast odd) (by exact_mod_cast lt)
      (by simpa) ratio hm
  have id := V.mul_nonsing_inv unit
  have vw : X * φ V⁻¹ = conjugates ζ := by
    rw [changeBasis, Matrix.mul_assoc, ← map_mul, id, map_one, Matrix.mul_one]
  obtain ⟨j, k, z, rest⟩ := find_column id (weight_total h rows nz recip vw)
  refine ⟨j, k, fun i => ?_⟩
  have e := congrArg (fun B : M ℂ => B i k) vw
  simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at e
  rw [sum_eq_single j] at e
  · rw [← e, mul_pow, ← Int.cast_pow, z, Int.cast_one, mul_one]
  · intro u _ ne
    rw [rest u ne, Int.cast_zero, mul_zero]
  · simp

end CatLib.RankFive.PerfectQuintic
