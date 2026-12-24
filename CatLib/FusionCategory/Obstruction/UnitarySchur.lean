/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:32:04 +08:00
-/
module

public import CatLib.FusionCategory.Obstruction.HigherSchur
public import CatLib.FusionCategory.Unitarity.CentralRows

/-! # Dual Schur positivity of a unitary categorification

This is the fusion-category implication of Liu, Palcoux and Wu, §§3 and 8.
It applies to noncommutative fusion rings. The central tensor product
realises the normalised product on coefficients, with no need to braid
the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter CatLib.Unitary
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C I A : Type*} [Category* C] [UnitaryFusionCategory C]
  [Fintype I] [Ring A] {B : BasedRingData I A} (Q : Categorification B ℂ C)

/-- The full dual Schur condition, including noncommutative fusion rings. -/
theorem Categorification.unitaryFusion_dualSchur : B.HasDualSchur Q.isUnital := by
  let := Fintype.ofEquiv I Q.indices
  obtain ⟨p,⟨_,hp⟩,_⟩ := (pseudoUnitary C).existsUnique_positivePivot
  apply B.dualSchur_of_rows
  intro f g hf hg
  obtain ⟨Z,hz,u,hu⟩ := Q.positiveRow_central p hp hf
  obtain ⟨W,hw,v,hv⟩ := Q.positiveRow_central p hp hg
  convert Q.central_positiveRow p hp (hz.tensor hw) (tensorFunctional u v) using 1
  funext i
  let j := Q.indices (B.dual i)
  have hn : pivotalDimension ℂ p j.rep ≠ 0 := by
    rw [hp]
    exact Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ j).ne'
  refine Eq.trans ?_ (transfer_coefficient_tensor p Z W j.rep hn u v).symm
  dsimp only [j]
  rw [hu,hv,hp,← Q.fpDim_basis,B.fpDim_dual]

/-- A failed character triple excludes unitary realisations with any labelling. -/
theorem no_unitary_categorification {α β γ : A →+* ℂ} (bad : ¬ 0 ≤ B.schurSum α β γ) :
    ¬ Nonempty (Categorification B ℂ C) := by
  rintro ⟨Q⟩
  exact bad (B.schurSum_nonneg Q.isUnital Q.unitaryFusion_dualSchur α β γ)

/-- Etingof, Nikshych and Ostrik, Theorem 4.1(ii). The commutative case
follows, and for a noncommutative fusion ring the conclusion still holds
for all of its one-dimensional characters. -/
theorem Categorification.unitary_character_moment_nonneg {J : Type*} [Fintype J]
    (χ : J → A →+* ℂ) :
    0 ≤ ∑ i, (fusionFPDim ℂ (Q.indices i).rep : ℂ) ^ 2 *
      ∏ j, χ j (B.basis i) / (fusionFPDim ℂ (Q.indices i).rep : ℂ) := by
  simpa only [Q.fpDim_basis] using
    BasedRingData.normalized_character_moment_nonneg Q.unitaryFusion_dualSchur χ

end CatLib
