/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:32:32 +08:00
-/
import CatLib.Models.SlTwo.BraidImages
import CatLib.Models.SlTwo.SU2

open CategoryTheory CatLib CatLib.SlTwo CatLib.ArtinBraid

example (k : ℕ) : IsWeaklyIntegralFusion (C := SU2 k) ℂ ↔
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 :=
  weaklyIntegral_iff ℂ (SU2.labels k) (SU2.data k).categoryTable_eq

example : ¬ IsIntegralFusion (C := SU2 2) ℂ :=
  (nonintegral_two ℂ (SU2.labels 2) (SU2.data 2).categoryTable_eq).1

example : ∃ X : SU2 4, Simple X ∧ fusionFPDim ℂ X = Real.sqrt 3 :=
  (nonintegral_four ℂ (SU2.labels 4) (SU2.data 4).categoryTable_eq).2

example (k : ℕ) (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4)
    (a X : SU2 k) (m : ℕ) : (Set.range (homRep ℂ a X m)).Finite := by
  have t := (SU2.data k).categoryTable_eq
  have h := (weaklyIntegral_iff ℂ (SU2.labels k) t).mpr hk
  exact (propertyF_of_weaklyIntegral ℂ (SU2.labels k) t h).homRep_finite ℂ X m a

example (k : ℕ) (h : IsWeaklyIntegralFusion (C := SU2 k) ℂ) :
    PropertyF (SU2.Hilbert k) :=
  PropertyF.of_faithful (SU2.forgetBases k).functor
    (propertyF_of_weaklyIntegral ℂ (SU2.labels k) (SU2.data k).categoryTable_eq h)

#print axioms CatLib.SlTwo.weaklyIntegral_iff
#print axioms CatLib.SlTwo.nonintegral_two
#print axioms CatLib.SlTwo.nonintegral_four
#print axioms CatLib.SlTwo.propertyF_of_weaklyIntegral

example (k : ℕ) : PropertyF (SU2 k) ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 :=
  (propertyF_iff_weaklyIntegral (SU2.labels k) (SU2.data k).categoryTable_eq).trans
    (weaklyIntegral_iff ℂ (SU2.labels k) (SU2.data k).categoryTable_eq)

example : ¬ (Set.range (rep (SU2.line 8 1) 4)).Finite :=
  infinite_fundamental_image (SU2.labels 8) (SU2.data 8).categoryTable_eq (by decide) (by decide)
    (SimpleClass.repOfIso (SU2.line 8 1)).symm

example : ¬ (Set.range (rep (SU2.line 3 1) 3)).Finite :=
  infinite_fundamental_image (SU2.labels 3) (SU2.data 3).categoryTable_eq (by decide) (by decide)
    (SimpleClass.repOfIso (SU2.line 3 1)).symm

#print axioms CatLib.SlTwo.spherical_of_table
#print axioms CatLib.SlTwo.fundamental_bracket
#print axioms CatLib.SlTwo.infinite_fundamental_image
#print axioms CatLib.SlTwo.propertyF_tfae
#print axioms CatLib.SlTwo.propertyF_iff_weaklyIntegral
