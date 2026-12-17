/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:28:56 +08:00
-/
module

public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.Modular.AlgebraicGaussSums

/-! # The two Gauss sums of a spherical center

Conjugating a Gauss sum inverts its twists and fixes the simple dimensions.
For the induced ribbon on the Drinfeld center this recovers both signs in
Müger, *From subfactors to categories and topology II*, Theorem 1.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- For complex ribbon fusion categories the inverse-twist sum
`∑ i, θᵢ⁻¹ * dᵢ ^ 2` is the conjugate of the positive Gauss sum. -/
theorem negativeGaussSum_eq_conj [BraidedCategory C] (r : RibbonStructure C) :
    negativeGaussSum ℂ r = conj (ribbonGaussSum r) := by
  change (∑ i, (twistScalar ℂ r i)⁻¹ * ribbonSimpleDimension r i ^ 2) = _
  unfold ribbonGaussSum
  rw [map_sum]
  simp only [map_mul, map_pow, ribbonSimpleDimension_real]
  simp_rw [Complex.inv_eq_conj (ribbonTwist_norm_one r _)]

/-- For the ribbon `r` induced by a spherical pivot `p`, both center Gauss sums
are the global dimension `D = ∑ i, pivotalDimension ℂ p i.rep ^ 2`. -/
theorem center_gaussSums [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    letI := FusionCategory.center ℂ C
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
    positiveGaussSum ℂ r = D ∧ negativeGaussSum ℂ r = D := by
  let := FusionCategory.center ℂ C
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have e := centerGaussSum_eq_dimension p hs r ht
  refine ⟨e, ?_⟩
  exact (negativeGaussSum_eq_conj r).trans ((centerGaussSum_real p hs r ht).trans e)

end CatLib.FusionCenter
