/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:55:43 +08:00
-/
module

public import CatLib.RepresentationTheory.HaarProjection

/-! # Linear independence of the matrix coefficients of compact groups -/

@[expose] public section

namespace CatLib.RepresentationTheory

open MeasureTheory MeasureTheory.Measure Module

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]

omit [Group G] [IsTopologicalGroup G] in
/-- Continuous functions with mutually orthogonal test functions and nonzero
diagonal pairings are linearly independent, with arbitrary index set. -/
theorem linearIndependent_of_integral_pairings {ι : Type*} (f q : ι → G → ℂ)
    (hf : ∀ i, Continuous (f i)) (hq : ∀ i, Continuous (q i))
    (hoff : ∀ i j, i ≠ j → (∫ g, q i g * f j g ∂μ) = 0)
    (hd : ∀ i, (∫ g, q i g * f i g ∂μ) ≠ 0) : LinearIndependent ℂ f := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a ha i hi
  have hzero (g : G) : ∑ j ∈ s, a j * f j g = 0 := by
    simpa using congrFun ha g
  have eq : (∑ j ∈ s, a j * (∫ g, q i g * f j g ∂μ)) = 0 := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum]
    · have h (g : G) : ∑ j ∈ s, a j * (q i g * f j g) = 0 := by
        simp_rw [← mul_left_comm (q i g), ← Finset.mul_sum, hzero, mul_zero]
      simp [h]
    · intro j _
      exact (continuous_const.mul ((hq i).mul (hf j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hoff i j hji.symm, mul_zero])
    (fun h ↦ (h hi).elim)] at eq
  exact (mul_eq_zero.mp eq).resolve_right (hd i)

variable {ι : Type*} {V : ι → Type*}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)] [∀ a, FiniteDimensional ℂ (V a)]
    (ρ : (a : ι) → Representation ℂ G (V a)) (hρ : ∀ a, ContinuousCoefficients (ρ a))
    [∀ a, (ρ a).IsIrreducible] [IsMulLeftInvariant μ]
    {J : ι → Type*} (b : (a : ι) → Basis (J a) ℂ (V a))

include hρ μ in
/-- For pairwise inequivalent irreducible continuous representations, take every
matrix entry in any basis of each space. These functions on the group are linearly
independent. Thus the coefficient map is injective on finite linear combinations. -/
theorem linearIndependent_matrixCoefficients
    (hdist : ∀ a a', a ≠ a' → IsEmpty (Representation.Equiv (ρ a) (ρ a'))) :
    LinearIndependent ℂ (fun p : Σ a, J a × J a ↦
      fun g ↦ (b p.1).coord p.2.1 (ρ p.1 g (b p.1 p.2.2))) := by
  classical
  let q (p : Σ a, J a × J a) (g : G) :=
    (b p.1).coord p.2.2 (ρ p.1 g⁻¹ (b p.1 p.2.1))
  apply linearIndependent_of_integral_pairings μ _ q
  · rintro ⟨a, i, j⟩
    exact hρ a _ _
  · rintro ⟨a, i, j⟩
    exact (hρ a _ _).comp continuous_inv
  · rintro ⟨a, i, j⟩ ⟨a', i', j'⟩ hne
    by_cases h : a = a'
    · subst a'
      dsimp [q]
      rw [integral_matrix_coefficients_self (ρ a) (hρ a) μ]
      by_cases hi : i = i'
      · subst i'
        have hj : j' ≠ j := fun h ↦ hne (by rw [h])
        simp [Basis.coord_apply, hj]
      · simp [Basis.coord_apply, hi]
    · have := hdist a a' h
      exact integral_matrix_coefficients_eq_zero (ρ a) (hρ a) μ (ρ a') (hρ a') _ _ _ _
  · rintro ⟨a, i, j⟩
    dsimp [q]
    rw [integral_matrix_coefficients_self (ρ a) (hρ a) μ]
    have : Nontrivial (V a) := ⟨⟨(b a) i, 0, (b a).ne_zero i⟩⟩
    have hn : (finrank ℂ (V a) : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := V a)).ne'
    simp [Basis.coord_apply, hn]

end CatLib.RepresentationTheory
