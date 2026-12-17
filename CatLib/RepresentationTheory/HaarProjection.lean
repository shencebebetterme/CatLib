/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:47:47 +08:00
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Haar projections in finite-dimensional complex representations -/

@[expose] public section

namespace CatLib.RepresentationTheory

open MeasureTheory MeasureTheory.Measure Module
open scoped Classical

variable {G V W : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Continuity of all matrix coefficients of the representation `ρ`. -/
def ContinuousCoefficients (ρ : Representation ℂ G V) : Prop :=
  ∀ (φ : Module.Dual ℂ V) (v : V), Continuous (fun g ↦ φ (ρ g v))

variable (ρ : Representation ℂ G V) (hρ : ContinuousCoefficients ρ)
    (μ : Measure G) [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] [FiniteDimensional ℂ V] in
include hρ in
private theorem integrable_coefficient (φ : Module.Dual ℂ V) (v : V) :
    Integrable (fun g ↦ φ (ρ g v)) μ :=
  (hρ φ v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Coordinatewise integration of `g ↦ ρ g v`. Its pairing with every linear
functional is the integral of that matrix coefficient. -/
noncomputable def haarProjection : V →ₗ[ℂ] V := by
  let b := Module.finBasis ℂ V
  exact {
    toFun := fun v ↦ ∑ i, (∫ g, b.coord i (ρ g v) ∂μ) • b i
    map_add' := by
      intro v w
      simp only [map_add, integral_add (integrable_coefficient ρ hρ μ _ v)
        (integrable_coefficient ρ hρ μ _ w), add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp [integral_const_mul, Finset.smul_sum, smul_smul] }

omit [IsTopologicalGroup G] in
/-- Pairing the Haar average with `φ` computes the usual scalar integral. -/
theorem dual_haarProjection (φ : Module.Dual ℂ V) (v : V) :
    φ (haarProjection ρ hρ μ v) = ∫ g, φ (ρ g v) ∂μ := by
  let b := Module.finBasis ℂ V
  change φ (∑ i, (∫ g, b.coord i (ρ g v) ∂μ) • b i) = _
  simp only [_root_.map_sum, map_smul, smul_eq_mul, ← integral_mul_const]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with g
    simpa only [Module.Basis.coord_apply, _root_.map_sum, map_smul, smul_eq_mul] using congrArg φ (b.sum_repr (ρ g v))
  · intro i _
    exact (integrable_coefficient ρ hρ μ (b.coord i) v).mul_const _

private lemma eq_of_dual {x y : V} (h : ∀ φ : Module.Dual ℂ V, φ x = φ y) : x = y := by
  let b := Module.finBasis ℂ V
  apply b.repr.injective
  ext i
  exact h (b.coord i)

/-- Normalized Haar averaging is a projection onto the invariant vectors. -/
theorem isProj_haarProjection [IsMulLeftInvariant μ] :
    LinearMap.IsProj ρ.invariants (haarProjection ρ hρ μ) := by
  constructor
  · intro v g
    apply eq_of_dual
    intro φ
    change (φ.comp (ρ g)) (haarProjection ρ hρ μ v) = _
    rw [dual_haarProjection, dual_haarProjection]
    simpa only [LinearMap.comp_apply, map_mul, Module.End.mul_apply] using
      integral_mul_left_eq_self (μ := μ) (fun a ↦ φ (ρ a v)) g
  · intro v hv
    apply eq_of_dual
    intro φ
    rw [dual_haarProjection]
    simp [(Representation.mem_invariants ρ v).mp hv]

include hρ in
/-- Integrating the character against Haar probability counts the invariant vectors. -/
theorem integral_character_eq_finrank_invariants [IsMulLeftInvariant μ] :
    (∫ g, ρ.character g ∂μ) = (Module.finrank ℂ ρ.invariants : ℂ) := by
  rw [← (isProj_haarProjection ρ hρ μ).trace]
  let b := Module.finBasis ℂ V
  simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  change (∫ g, ∑ i, b.coord i (ρ g (b i)) ∂μ) =
    ∑ i, b.coord i (haarProjection ρ hρ μ (b i))
  rw [integral_finsetSum _ (fun i _ ↦ integrable_coefficient ρ hρ μ (b.coord i) (b i))]
  simp only [dual_haarProjection]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Taking the Hom representation preserves continuity of all matrix coefficients.
In fixed bases its action is a product of three continuous matrix-valued maps. -/
theorem ContinuousCoefficients.linHom {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : ContinuousCoefficients ρ) (hσ : ContinuousCoefficients σ) :
    ContinuousCoefficients (ρ.linHom σ) := by
  intro φ A
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let F := φ.comp (Matrix.toLin b c).toLinearMap
  have hV : Continuous (fun g ↦ LinearMap.toMatrix b b (ρ g)) :=
    continuous_matrix fun i j ↦ by simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using hρ (b.coord i) (b j)
  have hW : Continuous (fun g ↦ LinearMap.toMatrix c c (σ g)) :=
    continuous_matrix fun i j ↦ by simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using hσ (c.coord i) (c j)
  have h := F.continuous_of_finiteDimensional.comp
    ((hW.matrix_mul (continuous_const (y := LinearMap.toMatrix b c A))).matrix_mul
      (hV.comp continuous_inv))
  convert h using 1
  funext g
  change φ ((ρ.linHom σ) g A) = φ ((Matrix.toLin b c) (_ * _ * _))
  congr 1
  apply (LinearMap.toMatrix b c).injective
  simp [Representation.linHom_apply, LinearMap.toMatrix_comp b c c,
    LinearMap.toMatrix_comp b b c, Matrix.mul_assoc]

include hρ in
/-- The Haar inner product of two characters is the dimension of the intertwiner
space. Evaluation at the inverse gives the dual character. -/
theorem integral_character_mul_character_inv
    (σ : Representation ℂ G W) (hσ : ContinuousCoefficients σ) [IsMulLeftInvariant μ] :
    (∫ g, σ.character g * ρ.character g⁻¹ ∂μ) =
      (Module.finrank ℂ (Representation.IntertwiningMap ρ σ) : ℂ) := by
  simp_rw [mul_comm (σ.character _), ← Representation.char_linHom,
    integral_character_eq_finrank_invariants _ (hρ.linHom hσ) μ,
    (Representation.invariantsEquivIntertwiningMap ρ σ).finrank_eq]

include hρ in
/-- Irreducible characters are orthonormal for Haar probability. -/
theorem haar_character_orthogonality
    (σ : Representation ℂ G W) (hσ : ContinuousCoefficients σ) [IsMulLeftInvariant μ]
    [ρ.IsIrreducible] [σ.IsIrreducible] :
    (∫ g, σ.character g * ρ.character g⁻¹ ∂μ) =
      if Nonempty (Representation.Equiv ρ σ) then (1 : ℂ) else 0 := by
  classical
  cases isEmpty_or_nonempty (Representation.Equiv ρ σ)
  · rw [integral_character_mul_character_inv ρ hρ μ σ hσ]
    simp [finrank_eq_zero_of_subsingleton, ‹IsEmpty (ρ.Equiv σ)›]
  · obtain φ : ρ.Equiv σ := Classical.choice inferInstance
    rw [Representation.char_iso φ, integral_character_mul_character_inv σ hσ μ σ hσ]
    simp

/-- Averaging the conjugates `σ(g) A ρ(g)⁻¹` produces an intertwining map. -/
noncomputable def haarAverageIntertwiner (σ : Representation ℂ G W)
    (hσ : ContinuousCoefficients σ) [IsMulLeftInvariant μ] (A : V →ₗ[ℂ] W) :
    Representation.IntertwiningMap ρ σ :=
  Representation.invariantsEquivIntertwiningMap ρ σ
    ⟨haarProjection (ρ.linHom σ) (hρ.linHom hσ) μ A,
      (isProj_haarProjection _ _ μ).map_mem A⟩

/-- The average between inequivalent irreducibles vanishes by Schur's lemma. -/
theorem haarAverageIntertwiner_eq_zero (σ : Representation ℂ G W)
    (hσ : ContinuousCoefficients σ) [IsMulLeftInvariant μ] [ρ.IsIrreducible] [σ.IsIrreducible]
    [IsEmpty (Representation.Equiv ρ σ)] (A : V →ₗ[ℂ] W) :
    haarAverageIntertwiner ρ hρ μ σ hσ A = 0 := Subsingleton.elim _ _

/-- For an irreducible representation, the average of an endomorphism is its
normalized trace times the identity. -/
theorem haarAverageIntertwiner_self [IsMulLeftInvariant μ] [ρ.IsIrreducible]
    (A : Module.End ℂ V) :
    (haarAverageIntertwiner ρ hρ μ ρ hρ A).toLinearMap =
      (LinearMap.trace ℂ V A / (Module.finrank ℂ V : ℂ)) • LinearMap.id := by
  let B := haarAverageIntertwiner ρ hρ μ ρ hρ A
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 B
  have he : B.toLinearMap = c • LinearMap.id := congrArg Representation.IntertwiningMap.toLinearMap hc.symm
  have ht : LinearMap.trace ℂ V B.toLinearMap = LinearMap.trace ℂ V A := by
    change LinearMap.trace ℂ V (haarProjection _ _ μ A) = _
    rw [dual_haarProjection]
    have hconj (g : G) : LinearMap.trace ℂ V ((ρ.linHom ρ) g A) = LinearMap.trace ℂ V A := by
      change LinearMap.trace ℂ V (ρ g * (A * ρ g⁻¹)) = _
      rw [LinearMap.trace_mul_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    simp_rw [hconj]
    simp
  change B.toLinearMap = _
  rw [he, map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  by_cases hn : (Module.finrank ℂ V : ℂ) = 0
  · have hz : Module.finrank ℂ V = 0 := by exact_mod_cast hn
    have : Subsingleton V := (Module.finrank_zero_iff (R := ℂ)).mp hz
    exact Subsingleton.elim _ _
  · rw [he, ← ht, mul_div_cancel_right₀ _ hn]

/-- Pairing the averaged rank-one operator with `φ` and `v` integrates the product
of its two matrix coefficients. This is the basis-free Schur orthogonality relation. -/
theorem integral_matrix_coefficients (σ : Representation ℂ G W) (hσ : ContinuousCoefficients σ)
    [IsMulLeftInvariant μ] (φ : Module.Dual ℂ W) (w : W) (ψ : Module.Dual ℂ V) (v : V) :
    (∫ g, ψ (ρ g⁻¹ v) * φ (σ g w) ∂μ) =
      φ (haarAverageIntertwiner ρ hρ μ σ hσ (ψ.smulRight w) v) := by
  let p : (V →ₗ[ℂ] W) →ₗ[ℂ] ℂ := φ.comp (LinearMap.applyₗ v)
  change _ = p (haarProjection (ρ.linHom σ) (hρ.linHom hσ) μ (ψ.smulRight w))
  rw [dual_haarProjection]
  apply integral_congr_ae
  filter_upwards with g
  simp [p, Representation.linHom_apply]

include hρ in
/-- Matrix coefficients of inequivalent irreducibles are orthogonal. -/
theorem integral_matrix_coefficients_eq_zero (σ : Representation ℂ G W)
    (hσ : ContinuousCoefficients σ) [IsMulLeftInvariant μ] [ρ.IsIrreducible] [σ.IsIrreducible]
    [IsEmpty (Representation.Equiv ρ σ)] (φ : Module.Dual ℂ W) (w : W)
    (ψ : Module.Dual ℂ V) (v : V) :
    (∫ g, ψ (ρ g⁻¹ v) * φ (σ g w) ∂μ) = 0 := by
  rw [integral_matrix_coefficients ρ hρ μ σ hσ, haarAverageIntertwiner_eq_zero]
  simp

include hρ in
/-- Within one irreducible representation the two pairings contract, with factor
`1 / dim V`. In an orthonormal basis these pairings are Kronecker deltas. -/
theorem integral_matrix_coefficients_self [IsMulLeftInvariant μ] [ρ.IsIrreducible]
    (φ ψ : Module.Dual ℂ V) (v w : V) :
    (∫ g, ψ (ρ g⁻¹ v) * φ (ρ g w) ∂μ) =
      ψ w / (Module.finrank ℂ V : ℂ) * φ v := by
  rw [integral_matrix_coefficients ρ hρ μ ρ hρ]
  change φ ((haarAverageIntertwiner ρ hρ μ ρ hρ (ψ.smulRight w)).toLinearMap v) = _
  rw [haarAverageIntertwiner_self]
  simp [LinearMap.trace_smulRight]

end CatLib.RepresentationTheory
