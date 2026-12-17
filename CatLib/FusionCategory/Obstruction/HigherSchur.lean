/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:40 +08:00
-/
module

public import CatLib.FusionCategory.Obstruction.Schur
public import CatLib.FusionRing.Analysis.HigherSchur

/-! # Character inequalities for braided categorifications

The two extra Perron characters in the dual Schur test give the
dimension-squared weight. This leaves the input family unrestricted,
including a single character. See Etingof, Nikshych and Ostrik,
*On a necessary condition for unitary categorification of fusion rings*,
Theorem 4.1(ii), in the case of a braided pseudo-unitary realization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped ComplexOrder

variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] {B : BasedRingData I A}

/-- For `dᵢ = FPdim(bᵢ)`, dual Schur positivity makes the weighted sum
`∑ i, dᵢ ^ 2 * ∏ j, (χⱼ(bᵢ) / dᵢ)` nonnegative. -/
theorem BasedRingData.normalized_character_moment_nonneg {u : B.IsUnital}
    (h : B.HasDualSchur u) (χ : J → A →+* ℂ) :
    0 ≤ ∑ i, (B.fpDim (B.basis i) : ℂ) ^ 2 *
      ∏ j, χ j (B.basis i) / (B.fpDim (B.basis i) : ℂ) := by
  let d := Complex.ofRealHom.comp (B.fpDimRingHom u (B.isTransitive_of_unital u))
  refine le_of_le_of_eq (B.higherSchur_nonneg h d d χ) ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← mul_div_assoc, sq]
  rfl

/-- For any pseudo-unitary braided categorification of `B`, the character
inequality holds in every arity, with weights from the actual simples
`Xᵢ = Q.indices i` of the category. -/
theorem Categorification.normalized_character_moment_nonneg {C : Type*} [Category* C]
    [BraidedFusionCategory ℂ C] (Q : Categorification B ℂ C)
    (pu : IsPseudoUnitary C) (χ : J → A →+* ℂ) :
    0 ≤ ∑ i, (fusionFPDim ℂ (Q.indices i).rep : ℂ) ^ 2 *
      ∏ j, χ j (B.basis i) / (fusionFPDim ℂ (Q.indices i).rep : ℂ) := by
  let := Fintype.ofEquiv I Q.indices
  simpa only [Q.fpDim_basis] using BasedRingData.normalized_character_moment_nonneg (Q.dualSchur pu) χ

end CatLib
