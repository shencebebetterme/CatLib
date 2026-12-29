/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:14:09 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuintic.ShortVector

/-! # A short basis element at conductor eleven

A criterion for the quintic case of Palcoux, *Grothendieck rings of
complex fusion categories, rank 5*, §14.2 (pp. 28–29), stated directly
for five algebraic integers and their conjugate table.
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

variable (σ : Fin 5 → Aut)
    (power : ∀ i, σ i ζ = ζ ^ (i.val + 1))

include h σ power

private theorem coordinates {x : ℂ} (real : conj x = x) (mem : x ∈ ℚ⟮ζ⟯)
    (int : IsIntegral ℤ x) :
    ∃ m : Fin 5 → ℤ, ∀ i, σ i x = ∑ j, (m j : ℂ) * conjugates ζ i j := by
  obtain ⟨m, hm⟩ := integral_coordinates h real mem int
  refine ⟨m, fun i => ?_⟩
  rw [← hm, map_sum]
  simp only [map_mul, map_intCast, map_basisValue h (σ i) i (power i)]

/-- A real integral table with orthogonal conjugate rows, d-number
row norms, and sufficiently small discriminant contains a nontrivial
element of absolute value at most two. -/
theorem short_element (F : ℂ) (b : Fin 5 → ℂ)
    (real : ∀ j, conj (b j) = b j) (mem : ∀ j, b j ∈ ℚ⟮ζ⟯)
    (int : ∀ j, IsIntegral ℤ (b j)) (identity : F = ∑ j, b j ^ 2)
    (rows : ∀ i k, ∑ j, σ i (b j) * σ k (b j) = if i = k then σ i F else 0)
    (nz : F ≠ 0) (recip : ∑ i, (σ i F)⁻¹ = 1)
    (ratio : ∀ i k, IsIntegral ℤ (σ i F / σ k F))
    {N : ℕ} (norm : ∏ i, σ i F = (N : ℂ)) (odd : Odd N) (lt : N < 11 ^ 6) :
    ∃ j, ‖b j‖ ≤ 2 ∧ b j ^ 2 ≠ 1 := by
  let X : M ℂ := Matrix.of fun i j => σ i (b j)
  have row : X * Xᵀ = diagonal (fun i => σ i F) := by
    ext i k
    simp only [X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, rows,
      Matrix.diagonal_apply]
  choose a ha using fun j => coordinates h σ power (real j) (mem j) (int j)
  let V : M ℤ := Matrix.of fun i j => a j i
  have eq : X = conjugates ζ * φ V := by
    ext i j
    simp only [V, X, Matrix.mul_apply, Matrix.of_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom]
    simpa [mul_comm] using ha j i
  have rep := coordinates h σ power (x := F)
    (by rw [identity, map_sum]; simp only [map_pow, real])
    (by rw [identity]; exact sum_mem (fun i _ => pow_mem (mem i) 2))
    (by rw [identity]; exact IsIntegral.sum _ (fun i _ => (int i).pow 2))
  obtain ⟨j, k, e⟩ := short_column h row (fun i => (map_ne_zero_iff (σ i) (σ i).injective).mpr nz)
    recip ratio norm odd lt rep eq
  have sqeq : b j ^ 2 = basisValue ζ k ^ 2 := by
    apply (σ 0).injective
    rw [map_pow, map_pow, map_basisValue h (σ 0) 0 (power 0)]
    exact e 0
  refine ⟨j, ?_, sqeq.symm ▸ sq_basisValue_ne_one h k⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqeq with z | z
  · rw [z]
    exact norm_basisValue_le h k
  · rw [z, norm_neg]
    exact norm_basisValue_le h k

end CatLib.RankFive.PerfectQuintic
