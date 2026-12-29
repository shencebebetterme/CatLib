/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:04:10 +08:00
-/
module

import CatLib.Classification.RankFive.BraidedExistence
import CatLib.Classification.RankFive.DegenerateReduction
import CatLib.Classification.RankFive.MixedDimensions

/-! # Rank five without any nondegeneracy, pivotality or integrality assumptions -/

noncomputable section
open CatLib CategoryTheory

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (rank : Nat.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C :=
  RankFive.spherical_and_pseudoUnitary rank

example {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (rank : Nat.card (SimpleClass C) ≤ 5) : Nonempty (RibbonStructure C) :=
  LowRankModular.ribbon_of_rank_le_five rank

#print axioms CatLib.RankFive.mixed_of_nonintegral
#print axioms CatLib.RankFive.MixedInvolution.quotient_labels
#print axioms CatLib.RankFive.MixedInvolution.of_nonintegral
#print axioms CatLib.RankFive.spherical_and_pseudoUnitary
#print axioms CatLib.LowRankModular.ribbon_of_rank_le_five
