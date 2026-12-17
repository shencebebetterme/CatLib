/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:47:13 +08:00
-/
import CatLib.LieTheory.EnvelopingAlgebra.SplitCasimir
import CatLib.CategoryTheory.Monoidal.Duality.TensorMates
import CatLib.TensorCategory.Ribbon.DrinfeldComparison
import CatLib.TensorCategory.Ribbon.NegligibleIdeal

/-! # Clients for the Casimir and ribbon identities in BK Chapters 1–3 -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib
open scoped TensorProduct

section
variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm K L)
  (hB : B.Nondegenerate) (b : Module.Basis ι K L)

-- The two noncommuting terms in the three-point curvature cancel.
example (h : B.lieInvariant L) :
    let Ω := LieTheory.splitCasimir B hB b
    (TensorLeg.firstTwo Ω + TensorLeg.outerTwo Ω) * TensorLeg.lastTwo Ω =
      TensorLeg.lastTwo Ω * (TensorLeg.firstTwo Ω + TensorLeg.outerTwo Ω) :=
  (LieTheory.splitCasimir_infinitesimal_braid B hB b h).eq

end

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  (r : RibbonStructure C)

-- The two changes of orientation cancel on closed strands.
example (X : C) : r.trace (𝟙 ((Xᘁ : C)ᘁ : C)) = r.trace (𝟙 X) := by
  rw [r.trace_id_dual, r.trace_id_dual]

-- Neither linearity nor semisimplicity is needed when taking retracts.
example [HasZeroMorphisms C] {X Y Z : C} (h : NegligibleObject r X)
    (i : Z ⟶ (Xᘁ : C) ⊗ Y) (p : (Xᘁ : C) ⊗ Y ⟶ Z) (e : i ≫ p = 𝟙 Z) :
    NegligibleObject r Z := (h.rightDual.tensorRight Y).of_retract i p e

end

#print axioms LieTheory.splitCasimir_eq
#print axioms LieTheory.splitCasimir_commute
#print axioms LieTheory.splitCasimir_infinitesimal_braid
#print axioms LieTheory.splitCasimir_eigenvalue
#print axioms exactPairing_mate_associator
#print axioms exactPairing_mate_braiding
#print axioms exactPairing_mate_inverse_braiding
#print axioms exactPairing_tensor_evaluation_braiding
#print axioms exactPairing_tensor_evaluation_inverse_braiding
#print axioms exactPairing_tensor_coevaluation_braiding
#print axioms exactPairing_tensor_coevaluation_inverse_braiding
#print axioms drinfeldIso_inv_tensor
#print axioms BraidingTwist.drinfeldIso_inv_unit
#print axioms RibbonStructure.drinfeldIso_inv_dual
#print axioms RibbonStructure.trace_id_dual
#print axioms NegligibleMorphism.tensorLeft
#print axioms NegligibleMorphism.tensorRight
#print axioms NegligibleMorphism.leftMate
#print axioms NegligibleMorphism.rightMate
#print axioms NegligibleObject.leftDual
#print axioms NegligibleObject.rightDual
#print axioms NegligibleObject.of_retract
#print axioms isZero_project_iff_negligible
#print axioms negligibleObject_biproduct_iff
