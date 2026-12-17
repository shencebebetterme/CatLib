/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:23:45 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticUnsquaredMoments
public import CatLib.FusionCategory.Sphericalization.GaloisTwistMeasure
public import CatLib.NumberTheory.FiniteGaloisAverage
public import CatLib.NumberTheory.RealCyclotomicIntersection

/-! # One Galois-averaged measure for all applicable unsquared twist orders -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical Polynomial
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- A common list of embeddings averages the unsquared twists in every order.
The lifts fixing indicator values can be chosen separately for each order.
The factor four scales the probability measure to the normalization of §3. -/
theorem quartic_galois_measure (rank : Fintype.card (SimpleClass C) = 4) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let w := centerWeight p
    let z := twistScalar ℂ r
    ∃ m : ℕ, 0 < m ∧ ∃ γ : Fin m → (ℂ ≃ₐ[ℚ] ℂ), ∀ n : ℕ,
      (∃ τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ),
        (∀ j, ∑ i, τ i (positiveLiftDimension sd j / signedSquaredDimension sd) =
          if j=fusionUnitClass ℂ then 1 else 0) ∧
        (∀ i x, x ∈ indicatorValueField ℂ n → τ i x=x)) →
      (4 / (m : ℂ)) * (∑ i, ∑ b, γ i (w b) * γ i (z b)^n) = if Even n then 1 else 1/2 := by
  simpa only [rank,Nat.cast_ofNat] using galois_twist_measure sd

/-- The measure of §3 works simultaneously for every positive order where
the signed dimension field has trivial intersection with the indicator field. -/
theorem quartic_measure_of_disjoint (rank : Fintype.card (SimpleClass C) = 4)
    (full : Module.finrank ℚ (signedDimensionField sd) = 4) [IsGalois ℚ (signedDimensionField sd)] :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    ∃ m : ℕ, 0 < m ∧ ∃ γ : Fin m → (ℂ ≃ₐ[ℚ] ℂ), ∀ n : ℕ, 0 < n →
      signedDimensionField sd ⊓ indicatorValueField ℂ n = ⊥ →
      (4 / (m : ℂ)) * (∑ i, ∑ b, γ i (centerWeight p b) * γ i (twistScalar ℂ r b)^n) =
        if Even n then 1 else 1/2 := by
  simpa only [rank,Nat.cast_ofNat] using galois_twist_measure_of_disjoint sd (full.trans rank.symm)

end CatLib.RankFour
