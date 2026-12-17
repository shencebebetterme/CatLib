/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.DimensionQuotient
public import CatLib.Classification.RankTwo.Pivotal.ModularDimensionCharacter

/-! # Formal-codegree divisibility in a spherical category

The trace of the Frobenius–Perron projector on the induction of the unit
computes the ratio of the spherical and Frobenius–Perron global dimensions.
Its image is an object of the base category and has algebraic integer
dimension. A spherical cover of a rank-two category gets its positive
character from the forgetful tensor functor.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
namespace CatLib.RankTwo
open CatLib.FusionCenter

variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]

/-- The global-dimension quotient is an algebraic integer on any spherical
fusion category admitting a faithful exact tensor functor to a rank-two base. -/
theorem spherical_cover_dimension_quotient
    {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (F : E ⥤ C) [F.Monoidal] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]
    (hr : Fintype.card (SimpleClass C) = 2) (p : PivotalStructure E) (hs : p.IsSpherical) :
    IsIntegral ℤ ((∑ i : SimpleClass E, pivotalDimension ℂ p i.rep ^ 2) /
      (fusionGlobalFPDim (C := E) ℂ : ℂ)) := by
  obtain ⟨χ, hpos⟩ := ModularDimension.positive_character_of_rankTwo_functor F hr
  exact spherical_dimension_quotient_isIntegral p hs χ hpos

end CatLib.RankTwo
