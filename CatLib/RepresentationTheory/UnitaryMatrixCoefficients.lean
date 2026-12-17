/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:56:55 +08:00
-/
module

public import CatLib.RepresentationTheory.HaarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Schur orthogonality in a unitary basis -/

@[expose] public section

namespace CatLib.RepresentationTheory

open MeasureTheory MeasureTheory.Measure Module
open scoped ComplexConjugate InnerProductSpace Classical

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)

omit [FiniteDimensional ℂ V] in
include hu in
/-- In a unitary representation the coefficient at the inverse is the conjugate
of the coefficient with its two vectors interchanged. -/
theorem unitary_coefficient_inv (g : G) (v w : V) :
    inner ℂ v (ρ g⁻¹ w) = conj (inner ℂ w (ρ g v)) := by
  rw [inner_conj_symm]
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    using (hu g v (ρ g⁻¹ w)).symm

include hu in
/-- For a unitary group representation `χ(g⁻¹) = conj (χ(g))`. -/
theorem unitary_character_inv (g : G) : ρ.character g⁻¹ = conj (ρ.character g) := by
  let b := stdOrthonormalBasis ℂ V
  simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b.toBasis,
    Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, b.coe_toBasis, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact unitary_coefficient_inv ρ hu g _ _

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (hρ : ContinuousCoefficients ρ)
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

include hu hρ in
/-- In an orthonormal basis the Haar inner products of matrix entries of an
irreducible unitary representation are `δᵢₖ δⱼₗ / dim V`. -/
theorem integral_unitary_matrix_entries [ρ.IsIrreducible] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) (i j k l : ι) :
    (∫ g, conj (inner ℂ (b i) (ρ g (b j))) * inner ℂ (b k) (ρ g (b l)) ∂μ) =
      (if j = l then (1 : ℂ) else 0) / (finrank ℂ V : ℂ) * (if k = i then 1 else 0) := by
  simp_rw [← unitary_coefficient_inv ρ hu]
  have h := integral_matrix_coefficients_self ρ hρ μ
    ((innerSL ℂ (b k)).toLinearMap) ((innerSL ℂ (b j)).toLinearMap) (b i) (b l)
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    orthonormal_iff_ite.mp b.orthonormal] using h

section Families

variable {ι : Type*} {U : ι → Type*} [∀ a, NormedAddCommGroup (U a)]
    [∀ a, InnerProductSpace ℂ (U a)] [∀ a, FiniteDimensional ℂ (U a)]
    (σ : (a : ι) → Representation ℂ G (U a)) (hσ : ∀ a, ContinuousCoefficients (σ a))
    [∀ a, (σ a).IsIrreducible]
    (hunit : ∀ a g x y, inner ℂ (σ a g x) (σ a g y) = inner ℂ x y)
    (hdist : ∀ a a', a ≠ a' → IsEmpty (Representation.Equiv (σ a) (σ a')))
    {J : ι → Type*} [∀ a, Fintype (J a)] (b : (a : ι) → OrthonormalBasis (J a) ℂ (U a))

/-- The `(i,j)` matrix entry of a continuous unitary representation in a chosen
orthonormal basis, indexed jointly over a family of representation spaces. -/
noncomputable def unitaryEntry (p : Σ a, J a × J a) (g : G) : ℂ :=
  inner ℂ (b p.1 p.2.1) (σ p.1 g (b p.1 p.2.2))

include hσ hunit hdist in
/-- The Gram matrix of the complete family of matrix entries is diagonal, with
diagonal value the reciprocal of the corresponding representation dimension. -/
theorem integral_unitaryEntry_pair (p q : Σ a, J a × J a) :
    (∫ g, conj (unitaryEntry σ b p g) * unitaryEntry σ b q g ∂μ) =
      if p = q then (finrank ℂ (U p.1) : ℂ)⁻¹ else 0 := by
  classical
  rcases p with ⟨a, i, j⟩
  rcases q with ⟨a', k, l⟩
  by_cases ha : a = a'
  · subst a'
    unfold unitaryEntry
    rw [integral_unitary_matrix_entries (σ a) (hunit a) (hσ a) μ]
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj, Ne.symm]
  · have := hdist a a' ha
    have hn : (⟨a, i, j⟩ : Σ a, J a × J a) ≠ ⟨a', k, l⟩ := fun h ↦ ha (congrArg Sigma.fst h)
    simp only [hn, ↓reduceIte]
    unfold unitaryEntry
    simp_rw [← unitary_coefficient_inv (σ a) (hunit a)]
    exact integral_matrix_coefficients_eq_zero (σ a) (hσ a) μ (σ a') (hσ a')
      ((innerSL ℂ (b a' k)).toLinearMap) _ ((innerSL ℂ (b a j)).toLinearMap) _

include hσ hunit hdist in
/-- The algebraic coefficient map preserves the dimension-rescaled inner product.
The finite set `s` may contain the union of the supports of any two coefficient
arrays `x` and `y`. This gives the isometry on the algebraic direct sum. -/
theorem integral_unitaryEntry_sum (s : Finset (Σ a, J a × J a)) (x y : (Σ a, J a × J a) → ℂ) :
    (∫ g, conj (∑ p ∈ s, x p * unitaryEntry σ b p g) *
      (∑ q ∈ s, y q * unitaryEntry σ b q g) ∂μ) =
      ∑ p ∈ s, conj (x p) * y p / (finrank ℂ (U p.1) : ℂ) := by
  classical
  have hc (p : Σ a, J a × J a) : Continuous (unitaryEntry σ b p) :=
    hσ p.1 ((innerSL ℂ (b p.1 p.2.1)).toLinearMap) _
  have hex (g : G) :
      conj (∑ p ∈ s, x p * unitaryEntry σ b p g) * (∑ q ∈ s, y q * unitaryEntry σ b q g) =
      ∑ p ∈ s, ∑ q ∈ s, (conj (x p) * y q) * (conj (unitaryEntry σ b p g) * unitaryEntry σ b q g) := by
    simp only [_root_.map_sum, map_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hI (p q : Σ a, J a × J a) :
      Integrable (fun g ↦ (conj (x p) * y q) *
        (conj (unitaryEntry σ b p g) * unitaryEntry σ b q g)) μ :=
    (continuous_const.mul ((Complex.continuous_conj.comp (hc p)).mul (hc q))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hex]
  rw [integral_finsetSum s (fun p _ ↦ integrable_finsetSum s fun q _ ↦ hI p q)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_finsetSum s (fun q _ ↦ hI p q)]
  simp_rw [integral_const_mul, integral_unitaryEntry_pair μ σ hσ hunit hdist b]
  simp [mul_ite, hp, div_eq_mul_inv]

end Families
end CatLib.RepresentationTheory
