/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:49:58 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleCharacters
public import CatLib.Modular.HopfLink

/-! # The two Gauss sums and oriented S-entries of a finite group double

The normalized spherical structure on the graded category assigns one
to each of its |G| simple dimensions. The center calculation applies to
arbitrary normalized cocycles and in particular to BK 3.2.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory FusionCenter
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω) [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]

set_option maxHeartbeats 900000 in
/-- The center has positive and negative Gauss sums equal to the group order. -/
theorem centerGaussSums :
    ribbonGaussSum (centerRibbon h) = (Fintype.card G : ℂ) ∧
    (∑ i : SimpleClass (Center (TwistedGradedVec ω h)),
      (twistScalar ℂ (centerRibbon h) i)⁻¹ * ribbonSimpleDimension (centerRibbon h) i ^ 2) =
      (Fintype.card G : ℂ) := by
  let := Fintype.ofEquiv G (degreeClasses h)
  have e : ribbonGaussSum (centerRibbon h) = (Fintype.card G : ℂ) := by
    rw [centerGaussSum_eq_dimension (normalizedPivot h) (normalizedPivot_spherical h) (centerRibbon h)
      (centerBraidingTwist_induced (normalizedPivot h))]
    simp only [normalizedPivot_simple, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_congr (degreeClasses h).symm]
  refine ⟨e, ?_⟩
  have eq := congrArg conj e
  simp only [ribbonGaussSum, map_sum, map_mul, map_pow, ribbonSimpleDimension_real,
    map_natCast] at eq
  simp_rw [← Complex.inv_eq_conj (ribbonTwist_norm_one (centerRibbon h) _)] at eq
  exact eq

end CatLib.TwistedGradedVec

namespace CatLib.TwistedDouble
open CategoryTheory FusionCenter TwistedGradedVec
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]

/-- Switching to the BK orientation conjugates the commuting-pair sum of
centralizer characters, and preserves the real denominator |G|. -/
theorem orientedS_label (i j : SimpleLabel ω) :
    hopfLinkMatrix ℂ (centerRibbon h) (centerClassification h n i)
      (centerClassification h n j) / Fintype.card G = conj (labelS i j) := by
  change (centerRibbon h).sMatrix ℂ (fusionDualClass ℂ (centerClassification h n i))
    (centerClassification h n j) / Fintype.card G = _
  rw [sMatrix_dual_left, TwistedGradedVec.sMatrix_eq_sum]
  simp only [labelS, fluxCharacter_label, map_div₀, map_natCast]

end CatLib.TwistedDouble
