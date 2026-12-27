/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:38:53 +08:00
-/
import papers.P2001_Ostrik_ModuleCategories.Main
import papers.P2018_Douglas_SchommerPries_Snyder_BalancedTensorProduct.Main
import papers.P2010_Davydov_CentreOfAnAlgebra.Main
import papers.P2001_Muger_QuantumDouble.Main
import papers.P2001_Schauenburg_MonoidalCenterAndBimodules.Main
import papers.P2001_Kirillov_Ostrik_McKayCorrespondence.Main
import papers.P2010_DavydovEtAl_WittGroup.Main
import papers.P2011_Davydov_Nikshych_Ostrik_StructureOfWittGroup.Main
import papers.P2010_DrinfeldEtAl_BraidedFusionCategoriesI.Main
import papers.P2009_Gelaki_Naidu_Nikshych_CentersOfGradedFusionCategories.Main
import papers.P2009_Naidu_Nikshych_Witherspoon_TwistedQuantumDoubles.Main
import papers.P2016_Davydov_Simmons_LagrangianAlgebras.Main
import papers.P20211109_Kong_AnyonCondensation.Main

/-! # Applications of the module and center results

These tests use only the reader. The final block audits the declarations
in the reader and their new supporting lemmas.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite Limits CatLib CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

section Modules
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v u
variable (k : Type*) [Field k] (C M : Type u) [Category.{v} C] [Category.{v} M]
  [Abelian M] [Linear k M]

-- A decomposable action cannot admit a connected separable presentation.
example [IsAlgClosed k] [CharZero k] [FusionCategory k C]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (hd : ¬ IsIndecomposableSemisimpleAction (C := C) (M := M))
    (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (E : ModuleEquivalence C M (RightModules A)) [E.toFunctor.Linear k] :
    Module.finrank k (𝟙_ C ⟶ A) ≠ 1 := by
  intro h
  exact hd ((ModuleInternalHom.indecomposable_iff_connected_presentation k C M).mpr
    ⟨Mon.mk A, sep, h, E, inferInstance⟩).2.2

-- Finiteness and exactness apply to the same universal tensor functor.
example [FiniteMultitensorCategory k C] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    (N : Type u) [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    (P : Type (max u v)) [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max u v} (C := C) (M := M) (N := N) (P := P) k)
    (m : M) (n : N) :
    FiniteAbelianCategory k P ∧ PreservesFiniteLimits (T.tensor.obj.first n) ∧
      PreservesFiniteLimits (T.tensor.obj.second m) :=
  ⟨T.finiteAbelian k, T.exterior_biexact.1 n, T.exterior_biexact.2 m⟩

open MonoidalLeftAction in
-- With only right exact orbit functors, a dimension calculation reduces to C.
example [FiniteMultitensorCategory k C] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [∀ X : Cᴹᵒᵖ, (actionLeft M X).Linear k]
    [∀ m : M, (actionRight Cᴹᵒᵖ m).Linear k]
    [∀ m : M, PreservesFiniteColimits (actionRight Cᴹᵒᵖ m)]
    (N : Type u) [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [∀ X : C, (actionLeft N X).Linear k]
    [∀ n : N, (actionRight C n).Linear k] [∀ n : N, PreservesFiniteColimits (actionRight C n)]
    (P : Type (max u v)) [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max u v} (C := C) (M := M) (N := N) (P := P) k)
    (m p : M) (n q : N) :
    ∃ X Y : C, Nonempty (ModuleInternalHom Cᴹᵒᵖ m p (mop X)) ∧
      Nonempty (ModuleInternalHom C n q Y) ∧
      Module.finrank k (T.tensor.obj.toFunctor.obj (m,n) ⟶ T.tensor.obj.toFunctor.obj (p,q)) =
        Module.finrank k (𝟙_ C ⟶ X ⊗ Y) := by
  obtain ⟨X, Y, h, g, ⟨e⟩⟩ := T.exists_exteriorHom_of_rightExact m p n q
  exact ⟨X, Y, h, g, e.finrank_eq⟩

end Modules

section Condensation
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A)

-- The descent functor itself is essentially surjective even for degenerate C.
example :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    (CentralCondensation.toCenter A).EssSurj := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  exact (CentralCondensation.localCenterEquivalence k A h).equiv.essSurj_functor

-- A modular local category has a modular center.
example (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A) (nd : IsMugerNondegenerate C) :
    letI := LocalModules.modular k A h r ht nd
    Nonempty (ModularFusionCategory k (Center (LocalModules A))) := by
  let := LocalModules.modular k A h r ht nd
  exact ⟨SphericalFusionCategory.modularCenterOver k _⟩

end Condensation

section Doubles
attribute [local instance] TwistedDouble.repBraidedFusion
universe u
variable {G k : Type u} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

-- Centralizers reverse any inclusion of the parameterized subcategories.
example (P Q : DoubleTriple ω) (le : P.K ≤ Q.K) (rev : Q.H ≤ P.H)
    (agree : ∀ a ∈ P.K, ∀ b ∈ Q.H, P.B a b = Q.B a b) :
    (TwistedDouble.subcategoryClassification h n Q).centralizer ≤
      (TwistedDouble.subcategoryClassification h n P).centralizer := by
  rw [TwistedDouble.subcategoryClassification_centralizer,
    TwistedDouble.subcategoryClassification_centralizer,
    TwistedDouble.subcategoryClassification_le_iff]
  exact ⟨rev, le, fun a ha b hb => congrArg Inv.inv (agree b hb a ha).symm⟩

end Doubles

#print axioms ModuleInternalHom.reconstructionFromSimple
#print axioms ModuleInternalHom.indecomposable_iff_connected_presentation
#print axioms RelativeDeligneTensorProduct.exists_finite_bimoduleModel
#print axioms LeftActionModules.bimoduleComparison
#print axioms RelativeDeligneTensorProduct.finiteAbelian
#print axioms RelativeDeligneTensorProduct.exterior_biexact
#print axioms actionRight_preservesFiniteLimits
#print axioms LinearModuleCategory.ofRightExact
#print axioms RelativeDeligneTensorProduct.exists_finite_bimoduleModel_of_rightExact
#print axioms RelativeDeligneTensorProduct.exterior_biexact_of_rightExact
#print axioms LeftActionModules.mapAdjunction
#print axioms LeftActionModules.mapExteriorIso
#print axioms LeftActionModules.exteriorHomLinearEquiv
#print axioms ModuleInternalHom.orbitAdditive
#print axioms ModuleInternalHom.rightHomActLinearEquiv
#print axioms RelativeDeligneTensorProduct.exteriorHomLinearEquiv
#print axioms RelativeDeligneTensorProduct.exists_exteriorHom_of_rightExact
#print axioms RelativeDeligneTensorProduct.pairUnit
#print axioms RelativeDeligneTensorProduct.pairCounit
#print axioms RelativeDeligneTensorProduct.productUnit
#print axioms RelativeDeligneTensorProduct.productCounit
#print axioms RelativeDeligneTensorProduct.productUnit_app
#print axioms RelativeDeligneTensorProduct.productCounit_app
#print axioms RelativeDeligneTensorProduct.pairAdjunction
#print axioms RelativeDeligneTensorProduct.leftAdjointOfExact
#print axioms RelativeDeligneTensorProduct.mapModuleFunctors_exact
#print axioms FullCenter.ofFusion
#print axioms FullCenter.homEquiv
#print axioms FullCenter.moritaAlgebraIso
#print axioms FullCenter.algebraIso_of_morita
#print axioms SphericalFusionCategory.modularCenterOver
#print axioms FusionCenter.center_ribbon_globalDimension_square_over
#print axioms FusionCenter.center_gaussSums
#print axioms FusionCenter.isMugerNondegenerate_center_of_fusion
#print axioms RibbonStructure.isModular_of_centerFusion
#print axioms FusionCenter.spherical_dimension_sum
#print axioms FusionCenter.sphericalCenterRibbon
#print axioms FusionCenter.centerCenter_fusion_of_ne_zero
#print axioms FusionCenter.sphericalCenterRibbon_modular
#print axioms FusionCenter.sphericalCenterRibbon_dimension
#print axioms FusionCenter.sphericalCenterRibbon_negative
#print axioms FusionCenter.sphericalCenterRibbon_gaussSums
#print axioms FusionCenter.modularCenterOfNonzero
#print axioms FusionCenter.quantumDouble
#print axioms CentralCondensation.centralAlgebra_connectedEtale
#print axioms CentralCondensation.localCenterEquivalence
#print axioms LocalModules.twist_restriction_matrix
#print axioms LocalModules.modular
#print axioms LocalModules.globalFPDim
#print axioms Witt.charge_local

-- Theorems 4.1 and 4.5 for arbitrary complex ribbon dimensions.
#print axioms LocalModules.etale_of_rigid
#print axioms LocalModules.ribbonScalarDim_eq_div
#print axioms LocalModules.sMatrix_restriction_over
#print axioms LocalModules.modularData
#print axioms LocalModules.normalized_modular_action
#print axioms LocalModules.branch_induction
#print axioms LocalModules.sMatrix_restriction
#print axioms LocalModules.branch_dimension_sum
#print axioms LocalModules.branch_normalization
#print axioms LocalModules.gaussSum_restriction
#print axioms LocalModules.globalDimension_restriction
#print axioms LocalModules.charge_restriction
#print axioms FusionCenter.positiveTwist_relations
#print axioms LocalModules.local_roots
#print axioms LocalModules.normalized_branching
#print axioms LocalModules.branching_of_rigid
#print axioms Witt.condensation
#print axioms Witt.exists_anisotropic_reduction
#print axioms Witt.exists_unique_anisotropic
#print axioms Witt.class_eq_iff_stablyEquivalent
#print axioms SuperWitt.baseChange
#print axioms SuperWitt.baseChange_classOf
#print axioms SuperWitt.baseChange_of_minimalExtension
#print axioms SuperWitt.baseChange_eq_zero_of_fpDim_four
#print axioms lagrangianRepresentation_iff_pointedCenter
#print axioms FusionGrading.neutralCarriers_essImage_iff_centralizes
#print axioms FusionGrading.neutralCenterEquivalence
#print axioms TwistedDouble.subcategoryClassification
#print axioms TwistedDouble.subcategoryClassification_iff
#print axioms TwistedDouble.subcategoryClassification_centralizer
#print axioms TwistedDouble.subcategoryClassification_le_iff
#print axioms TwistedDouble.subcategoryClassification_symmetric_iff
#print axioms TwistedGradedVec.connectedEtale_iff_datum
#print axioms TwistedGradedVec.lagrangian_iff_fullSupport
#print axioms TwistedEtaleDatum.fullSupportIsoFullCenter
#print axioms TwistedGradedVec.connectedEtale_condensation
#print axioms RightModules.freeMonoidal
#print axioms LocalModules.centerEmbedding
#print axioms CentralCondensation.inductionForgetIso
#print axioms CentralCondensation.negativeCenterFactorization
#print axioms RelativeDeligneTensorProduct.exists_finite_leftAlgebraPresentation
#print axioms LeftActionModules.exterior_leftExact_first
#print axioms LeftActionModules.exterior_leftExact_second
#print axioms FusionCenter.negativeGaussSum_eq_conj
#print axioms CentralCondensation.toCenterAdditive
#print axioms CentralCondensation.toCenterLinear
#print axioms FusionCenter.twistScalar_eq_of_restriction
#print axioms LocalModules.twist_restriction
#print axioms ClosedSimpleClasses.centralizer_comapEquivalence
#print axioms DoubleTriple.objects_le_iff
#print axioms TwistedDouble.repBraidedFusion
