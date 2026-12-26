/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:38:43 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Mixed
public import CatLib.FusionCategory.Deligne.FactorPivot

/-! # The spherical Deligne product of Fibonacci with its other form -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open DeligneTensorProduct RankFour FusionCenter
attribute [local instance] ClosedSimpleClasses.fusionCategory fusionProductCategory

/-- A separate type for the conjugate so that the two scalar actions can
be used simultaneously in a Deligne product. -/
def Other (_σ : ℂ ≃ₐ[ℚ] ℂ) := Category

instance otherCategory (σ : ℂ ≃ₐ[ℚ] ℂ) : CategoryTheory.Category (Other σ) :=
  inferInstanceAs (CategoryTheory.Category Category)

instance otherFusion (σ : ℂ ≃ₐ[ℚ] ℂ) : BraidedFusionCategory ℂ (Other σ) where
  toFusionCategory := FusionCategory.conjugate (C := Category) σ.toRingEquiv
  braided := braidedCategory

abbrev MixedProduct (σ : ℂ ≃ₐ[ℚ] ℂ) := FusionProduct ℂ Category (Other σ)

variable {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C]

/-- The pivotal structure on the displayed product is uniquely determined. -/
def IsMixedProduct (p : PivotalStructure C) : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ) ∧
    Subsingleton (PivotalStructure (MixedProduct σ)) ∧
    ∃ q : PivotalStructure (MixedProduct σ), q.IsSpherical ∧ PivotallyEquivalent ℂ q p

variable [Fintype (SimpleClass C)]

theorem mixed_product (p : PivotalStructure C) (hp : p.IsSpherical)
    (dim : mass p = 5) (h : Model.fibonacciSquared.Represents C) : IsMixedProduct p := by
  obtain ⟨S,T,fact,⟨f,lf,mf,_⟩,σ,hσ,t⟩ := mixed_factors p dim h
  obtain ⟨P⟩ := SquareFactors.of_model h
  let := unique_pivot P.index (by
    rw [P.table]
    decide)
  have u : PivotallyEquivalent ℂ (p.restrict T.property.ι) (show PivotalStructure (Other σ) from pivot) := t
  obtain ⟨g,lg,mg,_⟩ := u
  let : BraidedFusionCategory ℂ Category := BraidedFusionCategory.ofExisting ℂ Category
  exact ⟨σ,hσ,fact.sphericalModels p hp f g⟩

end CatLib.Fibonacci
