/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:26:24 +08:00
-/
module

import CatLib.Classification.Modular.EmptyClasses
import CatLib.Classification.TwistInvariant
import CatLib.FusionCategory.FSymbol.BraidingParameters
import CatLib.FusionCategory.FSymbol.Five.Propagation
import CatLib.FusionCategory.FSymbol.MarkedClassification
import CatLib.FusionCategory.Finiteness.RibbonChoices
import CatLib.FusionCategory.IsotypicSpectrum
import CatLib.FusionCategory.Matrix.NormalForm
import CatLib.Models.Dihedral.Unitary
import CatLib.TensorCategory.Equivalence.BraidedModels
import CatLib.TensorCategory.Equivalence.Pivotal

/-! # Transfer of equivalences, markings and structural choices -/

namespace Tests.InvariantTransfer
open CategoryTheory CatLib CatLib.TensorCategory

/-- The target pivot is arbitrary, and the categories can have different sizes. -/
example {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]
    (e : IsTensorEquivalent k C D) (p : PivotalStructure C) (q : PivotalStructure D)
    (u : Subsingleton (PivotalStructure C)) : PivotallyEquivalent k p q :=
  (PivotallyEquivalent.iff_tensor_of_unique k p q u).mpr e

/-- Forgetting the twist recovers the given braiding as an actual structure. -/
example {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (lift : ∀ b : BraidedCategory C, letI := b; Nonempty (RibbonStructure C))
    (p : Subsingleton (PivotalStructure C)) (b : BraidedCategory C) :
    ((RibbonChoices.forgetEquivOfUniquePivot lift p).symm b).1 = b :=
  (RibbonChoices.forgetEquivOfUniquePivot lift p).apply_symm_apply b

/-- No rigidity, semisimplicity or invertibility of the scalar is required. -/
example {k : Type*} [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {S W : C} (p : Retract S W) (u : W ⟶ W) (a b : k)
    (h : p.i ≫ (a • u) = b • p.i) :
    a • ((p.r ≫ p.i) ≫ u) = b • (p.r ≫ p.i) :=
  (CatLib.Semisimple.retract_eigen_iff p u a b).mpr h

#print axioms CatLib.PivotallyEquivalent.iff_tensor_of_unique
#print axioms CatLib.LinearBraidedEquivalence.existsUnique_model
#print axioms CatLib.RibbonStructure.existsUnique_model_iff_of_unique_pivot
#print axioms CatLib.ClassifiedBy.braided_of_unique_pivot
#print axioms CatLib.FusionTable.Realization.existsUnique_tensor_of_based
#print axioms CatLib.FusionTable.BraidedRealization.card_nondegenerate_eq_zero_iff
#print axioms CatLib.Categorification.braidingsEquivOfTwist
#print axioms CatLib.Dihedral.Symbols.Weighted.unitary
#print axioms CatLib.Semisimple.quadratic_of_retract_spectrum
#print axioms FSymbol.gauge_iff_of_invariant
#print axioms FSymbol.MarkedClassification.existsUnique_based
#print axioms FSymbol.Five.Solution.propagate_character
#print axioms FusionMat.Coherent.normalForm

end Tests.InvariantTransfer
