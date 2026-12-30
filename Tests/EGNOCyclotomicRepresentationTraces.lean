/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:52:43 +08:00
-/
import CatLib.FusionCategory.Sphericalization.CyclotomicTraces
import CatLib.FusionCategory.Sphericalization.OrdinaryQuotient

open CategoryTheory CatLib
open scoped IntermediateField

section
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

example : Function.Surjective (IntrinsicSphericalization.forgetGrothendieckRing C) :=
  IntrinsicSphericalization.forgetGrothendieckRing_surjective C

example (ρ : GrothendieckRing C →+* Module.End ℂ V) :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ x, LinearMap.trace ℂ V (ρ x) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
  IntrinsicSphericalization.representation_traces_cyclotomic C ρ

example (χ : GrothendieckRing C →+* ℂ) :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∃ χ₀ : GrothendieckRing C →+* ℚ⟮ζ⟯, ∀ x, (χ₀ x : ℂ) = χ x :=
  IntrinsicSphericalization.character_defined_over_cyclotomic C χ

example : ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
    ∀ X : C, (fusionFPDim ℂ X : ℂ) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
  IntrinsicSphericalization.fusionFPDim_cyclotomic C

#print axioms IntrinsicSphericalization.forgetGrothendieckRing_surjective
#print axioms GrothendieckRing.exists_centralForget_average
#print axioms BasedRingData.trace_mem_of_centralAverage
#print axioms ModularDatum.trace_mem_of_sMatrix
#print axioms FusionCenter.trace_mem_spherical_center_field
#print axioms IntrinsicSphericalization.representation_traces_cyclotomic
#print axioms IntrinsicSphericalization.character_defined_over_cyclotomic
#print axioms IntrinsicSphericalization.fusionFPDim_cyclotomic
end
