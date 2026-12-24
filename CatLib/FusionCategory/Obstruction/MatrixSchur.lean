/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:33:30 +08:00
-/
module

public import CatLib.FusionCategory.Obstruction.UnitarySchur
public import CatLib.FusionRing.Analysis.MatrixMoments

/-! # The unitary categorification obstruction in arbitrary arity

Etingof, Nikshych and Ostrik, *On a necessary condition for unitary
categorification of fusion rings*, Theorem 4.1(i). We write
`dᵢ² ∏ⱼ (mⱼᵢ / dᵢ)` to include the small arities without truncated
subtraction in the exponent.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped ComplexOrder InnerProductSpace
variable {C I A : Type*} [Category* C] [UnitaryFusionCategory C]
  [Fintype I] [Ring A] {B : BasedRingData I A} (Q : Categorification B ℂ C)
  {J : Type*} [Fintype J] {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]
  (ρ : ∀ j, A →+* Module.End ℂ (V j)) (hρ : ∀ j, B.IsStarRepresentation (ρ j))

include hρ in
/-- The matrix-coefficient inequality for any finite family of unital star
representations, in particular for all irreducible ones. -/
theorem Categorification.unitary_matrix_moment_nonneg (v : ∀ j, V j) :
    0 ≤ ∑ i, (fusionFPDim ℂ (Q.indices i).rep : ℂ) ^ 2 *
      ∏ j, ⟪ρ j (B.basis i) (v j),v j⟫_ℂ / (fusionFPDim ℂ (Q.indices i).rep : ℂ) := by
  simpa only [Q.fpDim_basis] using B.matrix_moment_nonneg ρ hρ Q.unitaryFusion_dualSchur v

include hρ in
/-- The same criterion in the `v* π(x) v` notation of Liu, Palcoux and Wu. -/
theorem Categorification.unitary_column_moment_nonneg (v : ∀ j, V j) :
    0 ≤ ∑ i, (fusionFPDim ℂ (Q.indices i).rep : ℂ) ^ 2 *
      ∏ j, ⟪v j,ρ j (B.basis i) (v j)⟫_ℂ / (fusionFPDim ℂ (Q.indices i).rep : ℂ) := by
  simpa only [Q.fpDim_basis] using B.column_moment_nonneg ρ hρ Q.unitaryFusion_dualSchur v

include hρ in
/-- Test an input ring directly, without a labelling of any candidate category. -/
theorem no_unitary_of_matrix_moment (v : ∀ j, V j)
    (bad : ¬ 0 ≤ ∑ i, (B.fpDim (B.basis i) : ℂ) ^ 2 *
      ∏ j, ⟪v j,ρ j (B.basis i) (v j)⟫_ℂ / (B.fpDim (B.basis i) : ℂ)) :
    ¬ Nonempty (Categorification B ℂ C) := by
  rintro ⟨Q⟩
  exact bad (B.column_moment_nonneg ρ hρ Q.unitaryFusion_dualSchur v)

end CatLib
