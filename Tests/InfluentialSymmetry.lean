/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:18:44 +08:00
-/
import papers.P2006_Ostrik_DrinfeldDoubleModules.Main
import papers.P2005_Willerton_TwistedDrinfeldDouble.Main
import papers.P2000_Coste_Gannon_Ruelle_FiniteGroupModularData.Main
import papers.P2019_Burciu_Natale_FusionRulesOfEquivariantizations.Main
import papers.P2004_Muger_GaloisExtensions.Main
import papers.P2004_Kirillov_EquivariantModularCategories.Main
import papers.P2016_CuiEtAl_GaugingSymmetry.Main

/-! # Applications and axiom audits for the finite symmetry papers -/

open CategoryTheory CatLib CategoricalGroupAction
open scoped Classical

section Doubles
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

-- Equality of virtual classes can be tested one projective character at a time.
example (x y : GrothendieckRing (TwistedDouble.Rep h n))
    (e : ∀ c π, TwistedDouble.representationGroup h n x c π =
      TwistedDouble.representationGroup h n y c π) : x = y := by
  apply (TwistedDouble.representationGroup h n).injective
  ext c π
  exact e c π

end Doubles

section Stabilizer
variable (k : Type*) [Field k] {G C : Type*} [Group G] [Finite G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] [∀ g : G, (act C g).Linear k]
    [LocallyFinite k C] {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]

-- An invariant subspace is trivial or all of the multiplicity space,
-- even when the group order vanishes in the ground field.
example (f : X ⟶ Y.obj) (hf : f ≠ 0)
    (S : Subrepresentation (StabilizerLift.multiplicityRepresentation k X Y)) :
    S = ⊥ ∨ S = ⊤ := by
  have := StabilizerLift.multiplicityRepresentation_irreducible k (Y := Y) hf
  exact eq_bot_or_eq_top S

end Stabilizer

section Gauging
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C] {γ : FusionGrading k C G}
  (B : CrossedBraiding γ)

-- Modularity forces the full grading, so weak integrality can be tested
-- on the neutral component without separately assuming faithfulness.
example :
    letI := B.gaugedFusion
    letI := B.neutralBraidedFusion
    letI := B.gauging
    letI := B.neutralBraided
    ∀ r : RibbonStructure (EquivariantObject G C), r.IsModular k →
      (IsWeaklyIntegralFusion (C := EquivariantObject G C) k ↔
        IsWeaklyIntegralFusion (C := γ.Component 1) k) := by
  let := B.gaugedFusion
  let := B.neutralBraidedFusion
  let := B.gauging
  let := B.neutralBraided
  intro r hr
  have nd := (r.isModular_iff_isMugerNondegenerate_over k).mp hr
  exact γ.equivariant_weaklyIntegral_iff (B.gauging_nondegenerate_iff.mp nd).1

end Gauging

#print axioms TwistedGradedVec.exists_twistedSubgroupModuleEquivalence
#print axioms GradedVec.SubgroupAlgebra.semisimple_indecomposable
#print axioms TwistedGradedVec.cosetSimpleEquiv
#print axioms IsGroupTheoreticalFusion.exists_bimodulePresentation
#print axioms TwistedDouble.simpleClassification
#print axioms TwistedDouble.fpDim_simpleModule
#print axioms TwistedDouble.representationGroup
#print axioms TwistedDouble.representationGroup_simple
#print axioms TwistedGradedVec.hopfLink_eq_sum
#print axioms TwistedDouble.normalizedS_label
#print axioms TwistedDouble.twistScalar_label
#print axioms TwistedDouble.fusionMultiplicity_label
#print axioms EquivariantObject.semisimple_obj_of_simple
#print axioms EquivariantObject.exists_nonzero_iff_orbit
#print axioms EquivariantObject.finrank_hom_act_obj
#print axioms CategoricalGroupAction.StabilizerLift.groupExtension_central
#print axioms CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_scalar
#print axioms CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_irreducible
#print axioms EquivariantObject.compositionFPDim_simple
#print axioms GaloisAlgebra.existsUnique_twistedLocal
#print axioms Deequivariantization.recovery
#print axioms Deequivariantization.exists_crossed_recovery
#print axioms CrossedBraiding.gaugedFusion
#print axioms CrossedBraiding.gauging_hom
#print axioms EquivariantObject.inductionAdjunction
#print axioms EquivariantObject.coinductionAdjunction
#print axioms CrossedBraiding.gauging_modular_iff
#print axioms EquivariantObject.globalFPDim
#print axioms FusionGrading.faithful_iff_equivariant_globalFPDim
#print axioms FusionGrading.equivariant_weaklyIntegral_iff
#print axioms fusionGlobalFPDim_isIntegral
#print axioms rational_globalFPDim_iff_over
#print axioms weaklyIntegral_iff_of_rational_index
#print axioms CategoricalGroupAction.StabilizerLift.multiplicity_mem_of_ne_zero
