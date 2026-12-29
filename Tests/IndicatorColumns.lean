/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:30:31 +08:00
-/
module

public import CatLib.FusionCategory.Center.IndicatorColumn
public import CatLib.FusionCategory.Indicators.OddMultiplicity
public import CatLib.FusionCategory.Sphericalization.DimensionFieldConductor

/-! # Signs, central indicator columns and ordinary conductor bounds -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter CatLib.CharacterProjector
  CatLib.IntrinsicSphericalization CatLib.BalancedCover
open scoped CatLib.BalancedCover.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example (p : PivotalStructure C) {W X : C} [Simple X]
    (d : X ≅ Xᘁ) (odd : Odd (Module.finrank ℂ (X ⟶ W ⊗ (Wᘁ : C)))) :
    secondIndicator p X = 1 :=
  secondIndicator_of_odd_dual_product p d odd

variable [Fintype (SimpleClass C)]

example [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (χ : GrothendieckRing C →+* ℂ) (a : SimpleClass (Center C))
    (row : ∀ W : SimpleClass (Center C),
      centerNormalizedS p r a W = χ (GrothendieckRing.of W.rep.1) / dualCodegree χ) :
    ∑ b, centerNormalizedS p r (fusionUnitClass ℂ) b * (twistScalar ℂ r b)⁻¹ ^ 2 *
      centerNormalizedS p r b a =
    ∑ b, centerNormalizedS p r (fusionUnitClass ℂ) b * twistScalar ℂ r b ^ 2 *
      centerNormalizedS p r b a :=
  (Restriction.inverse_indicator_column p hs r ht χ a row).trans
    (Restriction.indicator_column p hs r ht χ a row).symm

example [Fintype (SimpleClass (Cover C))] [IsFusionCategory ℂ (Center (Cover C))]
    [Fintype (SimpleClass (Center (Cover C)))] {O : Type*} [Fintype O]
    (χ : O ↪ (GrothendieckRing C →+* ℂ))
    (η : (dimensionField C ≃ₐ[ℚ] dimensionField C) →* ℂˣ) :
    let c := (dimensionDirichletCharacter C η).conductor
    ∑ o, dimensionFieldFourierWeight C η
      ⟨dualCodegree (χ o),ordinaryCodegree_conjugate_mem_dimensionField (χ o) 1⟩
        ≤ Module.finrank ℚ (dimensionField C) * ((c.gcd 4 : ℝ) / c) :=
  (dimensionField_character_conductor_bounds C χ
    (I := Empty) ⟨Empty.elim, fun i => i.elim⟩ η).2.2

#print axioms secondIndicator_of_odd_dual_product
#print axioms Restriction.inverse_indicator_column
#print axioms dimensionField_character_conductor_bounds
