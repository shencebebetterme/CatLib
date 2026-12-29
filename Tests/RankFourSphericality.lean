/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:22:22 +08:00
-/
module

public import CatLib.Classification.RankFour.Sphericality

/-! # Rank-four sphericality from rank alone -/

open CategoryTheory CatLib CatLib.RankFour

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example (rank : Nat.card (SimpleClass C) = 4) : AdmitsSphericalStructure C :=
  spherical_of_rank_four rank

example (rank : Nat.card (SimpleClass C) = 4)
    (other : ¬ Model.fibonacciSquared.Represents C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C :=
  (galois_dichotomy_of_rank_four rank (FusionCenter.simpleDoubleDualIso ℂ)).resolve_right
    (fun e => other e.2.1)

#print axioms QuarticProfiles.census_six
#print axioms conductorBounds
#print axioms dimension_dichotomy_of_rank_four
#print axioms galois_dichotomy_of_rank_four
#print axioms spherical_of_rank_four
