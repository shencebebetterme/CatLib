/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:31:06 +08:00
-/
module

import CatLib.Classification.RankFive.BraidedSphericality

/-! # Rank-five nondegenerate sphericality without any marking -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
open CatLib.RankFive CatLib.IntrinsicSphericalization
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (rank : Nat.card (SimpleClass C) = 5)

-- The conclusion requires neither an enumeration of the simples nor a pivotal structure.
include nd rank in
example : AdmitsSphericalStructure C :=
  (spherical_and_pseudoUnitary_of_nondegenerate nd rank).1

-- Every choice of the double-dual comparisons gives the same test for saturation.
include nd rank in
example (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ e) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨σ,h⟩ := (spherical_and_pseudoUnitary_of_nondegenerate nd rank).2
  exact ⟨σ,(pseudoUnitary_conjugate_iff_dimension σ e).mp h⟩

-- In the presence of a nontrivial invertible class even conjugation is unnecessary.
include nd rank in
example [Nontrivial (Skeleton C)ˣ] : IsPseudoUnitary C := by
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card] at rank
  exact pseudoUnitary_of_weaklyIntegral (weaklyIntegral_of_units rank nd)


#print axioms CatLib.RankFive.spherical_and_pseudoUnitary_of_nondegenerate
#print axioms CatLib.RankFive.weaklyIntegral_of_grading
#print axioms CatLib.IntrinsicSphericalization.signedCharacter_bijective
#print axioms CatLib.IntrinsicSphericalization.perronMass_action
#print axioms CatLib.IntrinsicSphericalization.mixed_mass_integer
#print axioms CatLib.RankFive.braidedDescent
#print axioms CatLib.RankFive.ordinaryDescent
#print axioms CatLib.RankFive.quintic_conjugate
