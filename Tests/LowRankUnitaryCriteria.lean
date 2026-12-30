/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:58:47 +08:00
-/
module

import CatLib.Classification.LowRankUnitaryCriteria
import CatLib.FusionCategory.Unitarity.GaloisMorita

/-! # Intrinsic and arithmetic criteria for unitary models -/

noncomputable section
open CategoryTheory CatLib CatLib.TensorCategory CatLib.FusionCenter CatLib.GradedHilbert
open CatLib.LowRankRules
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (r : Nat.card (SimpleClass C) ≤ 5)
include r

example (h : minpoly ℤ (globalDim ℂ C) = minpoly ℤ (fusionGlobalFPDim (C := C) ℂ : ℂ)) :
    HasUnitaryConjugate C :=
  (hasUnitaryConjugate_iff_minpoly r).mpr h

example (h : Nonempty (UnitaryModel C)) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (fixed : ∀ (X : C) [Simple X] (e : X ≅ (doubleDual C).obj X),
      σ (squaredNormOfIso ℂ e) = squaredNormOfIso ℂ e) :
    letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
    Nonempty (UnitaryModel C) :=
  (unitaryModel_conjugate_iff_fixed r h σ).mpr
    ((h.some.hasUnitaryConjugate.pseudoUnitary.fix_globalDim_iff σ).mpr fixed)

-- The rank assumption is only on one Morita partner.
example {D : Type*} [Category* D] [FusionCategory ℂ D] (e : HaveEquivalentCenters ℂ C D) :
    HasUnitaryConjugate D ↔
      minpoly ℤ (globalDim ℂ C) = minpoly ℤ (fusionGlobalFPDim (C := C) ℂ : ℂ) :=
  e.hasUnitaryConjugate_iff.symm.trans (hasUnitaryConjugate_iff_minpoly r)

#print axioms HasUnitaryConjugate.center_iff
#print axioms HasPseudoUnitaryConjugate.center_iff
#print axioms HaveEquivalentCenters.hasUnitaryConjugate_iff
#print axioms HaveEquivalentCenters.hasPseudoUnitaryConjugate_iff
#print axioms LowRankRules.unitaryModel_iff_globalDim
#print axioms LowRankRules.unitaryModel_conjugate_iff_fixed
#print axioms LowRankRules.hasUnitaryConjugate_iff_minpoly
#print axioms LowRankRules.no_unitary_conjugate_iff_rank_and_dimension
#print axioms LowRankRules.simultaneous_unitaryModel_iff_minpoly
#print axioms LowRankRules.unitaryTensorClasses
