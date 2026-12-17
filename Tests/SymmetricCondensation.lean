/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:46:24 +08:00
-/
import CatLib.FusionCategory.Symmetric.CondensationInduction

/-! # Client tests for induction on positive symmetric fusion categories -/

noncomputable section
open CategoryTheory Limits CatLib
universe u v

variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [SymmetricCategory C]
    (pos : IsPositiveSymmetric C) (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)

example (M : RightModules A) : IsLocalModule A M := isLocalModule_of_symmetric A M

example :
    letI := h.1.1
    letI := LocalModules.braidedFusion ℂ A h
    letI := (LocalModules.braidedFusion ℂ A h).rigid
    IsPositiveSymmetric (LocalModules A) := pos.localModules A h

example :
    letI := h.1.1
    letI := LocalModules.braidedFusion ℂ A h
    IsTannakian ℂ (LocalModules A) → IsTannakian ℂ C :=
  IsTannakian.of_localModules ℂ A h

example (step : ∀ (D : Type (max u v)) [Category.{v} D] [FusionCategory ℂ D] [SymmetricCategory D],
    IsPositiveSymmetric D → (∃ i : SimpleClass D, i ≠ fusionUnitClass ℂ) →
    ¬ IsCompletelyAnisotropic ℂ D) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ G)) :=
  (isTannakian_iff_exists_fdRep ℂ C).mp (isTannakian_of_proper_condensation step C pos)

#print axioms IsPositiveSymmetric.dim_eq
#print axioms IsPositiveSymmetric.dim_ne_zero
#print axioms LocalModules.inclusionEquivalenceOfSymmetric
#print axioms LocalModules.symmetric
#print axioms LocalModules.symmetricFreeBraided
#print axioms LocalModules.globalFPDim_of_symmetric
#print axioms LocalModules.height_lt_of_symmetric
#print axioms IsPositiveSymmetric.localModules
#print axioms UnitHom.Small.functor
#print axioms UnitHom.Small.faithful
#print axioms UnitHom.Small.braided
#print axioms isTannakian_of_unitClass
#print axioms IsTannakian.of_braided
#print axioms IsTannakian.of_localModules
#print axioms isTannakian_of_proper_condensation
