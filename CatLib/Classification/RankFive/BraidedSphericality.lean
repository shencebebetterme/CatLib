/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:22:57 +08:00
-/
module

public import CatLib.Classification.RankFive.Sphericality
public import CatLib.Classification.RankFive.Quintic
public import CatLib.Classification.RankFive.QuarticCategory
public import CatLib.Classification.RankFive.TwoPairs

/-!
# Sphericality of nondegenerate braided categories of rank five

The signed descent of S. Palcoux, *Grothendieck rings of complex fusion
categories: rank 5*, §§3–6 (Hexagon 2611.00986v3), now applies to all
complex fusion categories of this rank. Retain the specialization and
the corresponding matrix criteria for a nondegenerate braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every nondegenerate braided complex fusion category of rank five admits
a spherical structure, and a scalar conjugate is pseudo-unitary. -/
theorem spherical_and_pseudoUnitary_of_nondegenerate
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (_nd : IsMugerNondegenerate C)
    (rank : Nat.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C :=
  spherical_and_pseudoUnitary rank

end CatLib.RankFive
