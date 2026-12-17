/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:22:27 +08:00
-/
import CatLib.FusionCategory.Symmetric.Deligne

/-! # Deligne reconstruction without a supplied fiber functor -/

open CategoryTheory MonoidalCategory CatLib CatLib.Tannaka CatLib.FusionCenter

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

example (pos : IsPositiveSymmetric C) (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ (A : C) (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧ ∃ f : X ⟶ A, f ≠ 0 :=
  pos.exists_connected_etale X hx

example : IsTannakian ℂ C ↔
    ∀ i : SimpleClass C, symmetricDimension ℂ i.rep = (fusionFPDim ℂ i.rep : ℂ) :=
  isTannakian_iff_positive

example : IsSuperTannakian ℂ C := isSuperTannakian_of_symmetric C

example : ∃ (G : Type) (_ : Group G), Finite G ∧
    ∃ (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
      letI : BraidedCategory (FDRep ℂ G) := (representationSymmetry ℂ u hu sq).toBraidedCategory
      Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ G)) :=
  exists_super_rep_equivalence C

#print axioms IsFiberFunctor.even
#print axioms IsFiberFunctor.symmetricDimension_eq_finrank
#print axioms IsTannakian.positive
#print axioms IsPositiveSymmetric.exists_connected_etale
#print axioms IsPositiveSymmetric.not_anisotropic
#print axioms IsPositiveSymmetric.isTannakian
#print axioms isTannakian_iff_positive
#print axioms isSuperTannakian_of_symmetric
#print axioms exists_super_rep_equivalence
