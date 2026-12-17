/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.FormalCodegreeIntegrality
public import CatLib.FusionCategory.Center.FormalCodegreeTrace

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
namespace CatLib
open FusionCenter

variable {E : Type*} [Category* E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [RigidCategory E] [MonoidalPreadditive E] [IsFusionCategory ℂ E] [Fintype (SimpleClass E)]

/-- ENO's dimension quotient in a spherical complex fusion category with
a positive character, via the FP idempotent of the central induction algebra. -/
theorem spherical_dimension_quotient_isIntegral (p : PivotalStructure E) (hs : p.IsSpherical)
    (χ : GrothendieckRing E →+* ℝ) (hpos : ∀ i : SimpleClass E, 0 < χ (GrothendieckRing.of i.rep)) :
    IsIntegral ℤ ((∑ i : SimpleClass E, pivotalDimension ℂ p i.rep ^ 2) /
      (fusionGlobalFPDim (C := E) ℂ : ℂ)) :=
  dimension_quotient_of_transfer_trace p hs χ hpos (transferEnd_trace_nonunit ℂ p)

end CatLib
