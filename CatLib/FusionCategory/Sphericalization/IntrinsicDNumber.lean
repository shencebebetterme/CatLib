/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:30:09 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.IntrinsicField
public import CatLib.FusionCategory.Dimension.SphericalGlobalDNumber

/-! # The intrinsic global dimension is a d-number

For any complex fusion category, the sphericalization has global dimension
twice the intrinsic dimension E. The projector for the Galois conjugate
of its pivotal character realizes E/σ(E) as an object dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory FusionCenter RankFour.DualPairCover
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem intrinsicDimension_isIntegral (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s) := by
  rw [intrinsicDimension_eq_sum C s]
  apply IsIntegral.sum
  intro i _
  have h : pivotalDimension ℂ (coverPivotal C) (positive C i) = simpleDimension C i :=
    coverPivotal_dimension C (positive C i)
  exact (h ▸ pivotalDimension_isIntegral ℂ (coverPivotal C) (positive C i)).pow 2

/-- Cancelling the rational factor two identifies the intrinsic Galois
quotient with the dimension of an actual object of the sphericalization. -/
theorem intrinsicDimension_galois_quotient_dimension
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ Y : Cover C, categoricalDimOfIso ℂ s / σ (categoricalDimOfIso ℂ s) =
      pivotalDimension ℂ (coverPivotal C) Y := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  obtain ⟨Y,hY⟩ := sphericalGlobalDimension_galois_quotient_dimension (coverPivotal C)
    (coverPivotal_spherical C) σ
  refine ⟨Y, ?_⟩
  simpa only [globalPivotalDimension_twice C (coverPivotal C) (coverPivotal_dimension C) s,
    map_mul, map_ofNat, mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using hY

/-- The intrinsic global dimension of any complex fusion category is a d-number. -/
theorem intrinsicDimension_isDNumber (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsDNumber (categoricalDimOfIso ℂ s) := by
  apply (isDNumber_iff_integral_ratios (intrinsicDimension_isIntegral s)).mpr
  intro σ
  obtain ⟨Y,hY⟩ := intrinsicDimension_galois_quotient_dimension s σ
  exact hY ▸ pivotalDimension_isIntegral ℂ (coverPivotal C) Y

/-- All the Ostrik coefficient tests therefore apply to the intrinsic
minimal polynomial in every rank. -/
theorem intrinsicDimension_ostrik (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    OstrikCoefficientCriterion (minpoly ℤ (categoricalDimOfIso ℂ s)) :=
  (isDNumber_iff_minpoly_coeff_dvd (intrinsicDimension_isIntegral s)).mp (intrinsicDimension_isDNumber s)

end CatLib.IntrinsicSphericalization
