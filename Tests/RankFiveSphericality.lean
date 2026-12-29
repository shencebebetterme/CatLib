/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:51:40 +08:00
-/
module

import CatLib.Classification.Sphericality
import CatLib.Classification.RankFive.QuinticNorm
import CatLib.Classification.RankFive.QuarticBounds

/-! # Spherical descent for arbitrary complex fusion categories of rank five -/

open CategoryTheory CatLib CatLib.RankFive

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example (rank : Nat.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C :=
  spherical_and_pseudoUnitary rank

example (rank : Nat.card (SimpleClass C) = 5)
    (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ e) = (fusionGlobalFPDim (C := C) ℂ : ℂ) :=
  dimension_of_rank_five rank e

example (rank : Nat.card (SimpleClass C) ≤ 5) : AdmitsSphericalStructure C :=
  spherical_of_rank_le_five rank

#print axioms SignedDeficit.degree_cases
#print axioms SignedDeficit.no_quadratic
#print axioms SignedDeficit.klein_bounds
#print axioms SignedDeficit.cycle_bounds
#print axioms SignedDeficit.no_quartic
#print axioms quintic_perron_odd
#print axioms galois_pseudoUnitary_of_rank_five
#print axioms spherical_of_rank_five
#print axioms dimension_of_rank_five
#print axioms spherical_of_rank_le_five
