/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:48:38 +08:00
-/
module

public import CatLib.Symmetry
public import CatLib.FusionCategory.Grading.RelativeModularity
public import CatLib.TensorCategory.Crossed.Gauging.Biequivalence

/-! # Symmetry, reconstruction and gauging -/

/-! ## A coherent action and its equivariant objects -/

-- The tensorators of the functors `T g` are compatible with `T g ∘ T h ≅ T (g*h)`.
#check CatLib.CategoricalGroupAction
#check CatLib.MonoidalGroupAction
#check CatLib.TensorGroupAction
#check CatLib.IsBraidedGroupAction
#check CatLib.EquivariantObject
#check CatLib.EquivariantObject.forget
#check CatLib.EquivariantObject.rigid

-- Induction `X ↦ ⨁ g, T g X` is both adjoints of the forgetful functor.
-- For `|G| ≠ 0` in the ground field, averaging splits the counit.
#check CatLib.EquivariantObject.inductionAdjunction
#check CatLib.EquivariantObject.coinductionAdjunction
#check CatLib.EquivariantObject.fusion
#check CatLib.EquivariantObject.fpDim_induction
-- `FPdim(Cᴳ) = |G| * FPdim(C)`.
#check CatLib.EquivariantObject.globalFPDim

-- Equivariant functors and transformations descend. Tensor and composition
-- comparisons make this compatible with equivalences of actions.
#check CatLib.EquivariantObject.mapFunctor
#check CatLib.EquivariantObject.mapTransformation
#check CatLib.EquivariantObject.mapFunctorMonoidal
#check CatLib.EquivariantObject.mapCompIso
#check CatLib.EquivariantObject.mapEquivalence

/-! ## Tannakian reconstruction and the function algebra -/

-- Reconstruction produces `G ≃ Aut⊗(F)` and a braided equivalence intertwining `F`
-- with the forgetful functor from `FDRep k G`.
#check CatLib.IsTannakian
#check CatLib.Tannaka.reconstruct
#check CatLib.isTannakian_iff_exists_fdRep
-- For a super fiber functor over `ℂ`, parity reconstructs a central `u` with `u² = 1`.
#check CatLib.Tannaka.IsSuperFiberFunctor
#check CatLib.Tannaka.IsSuperFiberFunctor.reconstruct
#check CatLib.isSuperTannakian_iff_exists_fdRep

-- The canonical symmetric dimension is an integer. Over ℂ it is ±FPdim,
-- and the ratio of spherical pivots supplies the required change of symmetry.
#check CatLib.FusionCenter.trace_symmetrizer
#check CatLib.FusionCenter.trace_antisymmetrizer
#check CatLib.FusionCenter.symmetricDimension_int
#check CatLib.integral_of_symmetric
#check CatLib.norm_symmetricDimension_rep
#check CatLib.PivotalStructure.parity
#check CatLib.IsPositiveSymmetric
#check CatLib.exists_positive_symmetry
#check CatLib.Parity.isSuperTannakian_of_koszul

-- Positive symmetry passes to local modules. A nontrivial connected
-- étale algebra strictly lowers the global dimension in the induction.
#check CatLib.IsPositiveSymmetric.antisymmetrizer_eq_zero
#check CatLib.IsPositiveSymmetric.symmetrizer_ne_zero
#check CatLib.IsPositiveSymmetric.separable_of_pairing
#check CatLib.IsPositiveSymmetric.localModules
#check CatLib.LocalModules.height_lt_of_symmetric
#check CatLib.IsPositiveSymmetric.exists_detecting_character
#check CatLib.OperatorSystem.Character.paired_bound
#check CatLib.OperatorSystem.Character.exists_universal
#check CatLib.IsPositiveSymmetric.exists_connected_etale

-- Deligne's theorem over ℂ requires no choice of fiber functor.
#check CatLib.isTannakian_iff_positive
#check CatLib.isSuperTannakian_of_symmetric
#check CatLib.exists_super_rep_equivalence

#check CatLib.FiniteGroupRepresentations.functionAlgebra
#check CatLib.FiniteGroupRepresentations.functionAlgebra_galois

/-! ## De-equivariantization -/

-- The canonical embedding V ↦ V ⊙ 𝟙 lands in Z(Cᴳ). Its image of the
-- function algebra is Ind(𝟙), compatibly with right translations.
#check CatLib.EquivariantObject.RegularRep.functor
#check CatLib.EquivariantObject.RegularRep.frame
#check CatLib.EquivariantObject.RepFrame.underlyingFullyFaithful
#check CatLib.EquivariantObject.RepFrame.regularAlgebraIso
#check CatLib.EquivariantObject.RepFrame.regularIso_translate

-- The central commutative algebra `Ind(𝟙)` has pointwise multiplication.
-- Its right modules recover `C` as a module category over `Cᴳ`.
#check CatLib.EquivariantObject.centralFunctionAlgebra
#check CatLib.EquivariantObject.regularModules
#check CatLib.EquivariantObject.recovery
#check CatLib.CentralMonObj.monoidal
#check CatLib.CentralMonObj.freeMonoidal
#check CatLib.EquivariantObject.recoveryMonoidal
#check CatLib.EquivariantObject.regularModules_globalFPDim_div

-- Recovery for the image of k^G carries the original coherent tensor action.
#check CatLib.EquivariantObject.RepFrame.equivariantRecovery
#check CatLib.EquivariantObject.RepFrame.recoveryMonoidal
#check CatLib.EquivariantObject.RepFrame.recovery_lineator_monoidal

-- Right translations act on modules over the image of `k^G`.
-- Galois descent gives the comparison `C ≌ (C_G)ᴳ`.
#check CatLib.Deequivariantization.action
#check CatLib.GaloisAlgebra.descent
#check CatLib.Deequivariantization.centralRecovery
#check CatLib.Deequivariantization.centralRecoveryMonoidal
-- The comparison in the center identifies the given embedding with
-- V ↦ V ⊙ 𝟙. Equivalences over Rep(G) induce equivariant equivalences.
#check CatLib.Deequivariantization.centralRecoveryIso
#check CatLib.Deequivariantization.centralRecoveryIso_monoidal
#check CatLib.Deequivariantization.centralRecoverySquare
#check CatLib.CentralSquare.deequivariantizeEquivalence
#check CatLib.CentralSquare.deequivariantize_lineator_monoidal
#check CatLib.CentralMonObj.BaseChange.freeComparison
#check CatLib.CentralSquare.recoveryIso
#check CatLib.CentralSquare.recoveryIso_monoidal
#check CatLib.EquivariantObject.RegularRep.centralSquare
#check CatLib.EquivariantObject.RegularRep.comparison_transformation
#check CatLib.EquivariantObject.RegularRep.comparison_comp

/-! ## Crossed braidings -/

-- On a homogeneous `X` of degree `g`, the crossing has target `T g Y ⊗ X`.
#check CatLib.CrossedBraiding
-- A trivial action allows exactly gradings with central support. In the
-- other direction any braided action works for a grading concentrated at 1.
#check CatLib.CrossedBraiding.ofCentralSupport
#check CatLib.CrossedBraiding.nonempty_trivial_iff
#check CatLib.CrossedBraiding.trivialAction
#check CatLib.CrossedBraiding.trivialGrading
#check CatLib.CrossedBraiding.gaugedIso_trivialGrading
#check CatLib.CrossedBraiding.neutralBraidedFusion
#check CatLib.CrossedBraiding.gauging
#check CatLib.CrossedBraiding.gaugedFusion
-- The two operations are inverse on equivalence classes and on bicategories.
#check CatLib.Gauging.correspondence
#check CatLib.Gauging.gauging_localEquivalence
#check CatLib.Gauging.ungaugingMapIso
#check CatLib.Gauging.bicategoricalCorrespondence
#check CatLib.CrossedBraiding.gauged_mugerCenter_sup_iff
-- `Cᴳ` is nondegenerate iff the grading is faithful and `C₁` is nondegenerate.
#check CatLib.CrossedBraiding.gauging_nondegenerate_iff

/-! ## Spherical graded centers -/

-- The pivot can be detected on simple objects by its dimensions.
-- A faithful crossed action preserves any pivot.
#check CatLib.FusionCenter.PivotalPair.preserves_iff_scalarDim
#check CatLib.CrossedBraiding.preservesPivot
#check CatLib.CrossedBraiding.twist
#check CatLib.CrossedBraiding.twist_naturality
#check CatLib.CrossedBraiding.IsRibbon
#check CatLib.CrossedBraiding.neutralRibbon_twist
#check CatLib.CrossedBraiding.IsModular
#check CatLib.CrossedBraiding.IsModular.gauging

-- Over an algebraically closed field, componentwise finiteness and
-- nonzero neutral dimension suffice for modularity of the neutral ribbon.
-- The group may be infinite.
#check CatLib.IsTensorSubcategory.relativePivotal_forget
#check CatLib.IsTensorSubcategory.relativePivotal_spherical
#check CatLib.IsTensorSubcategory.relativeCenter_semisimple
#check CatLib.IsTensorSubcategory.relativeCenter_induction
#check CatLib.SemisimpleGrading.relativeGrading_faithful
#check CatLib.SemisimpleGrading.relativeGrading_finite
#check CatLib.SemisimpleGrading.relativeNeutral_isModular
#check CatLib.SemisimpleGrading.Crossing.tensorAction
#check CatLib.SemisimpleGrading.Crossing.cross
#check CatLib.SemisimpleGrading.Crossing.hexagon_forward
#check CatLib.SemisimpleGrading.Crossing.hexagon_reverse
#check CatLib.SemisimpleGrading.Crossing.equivariance
#check CatLib.SemisimpleGrading.relativeNeutral_cross
#check CatLib.SemisimpleGrading.relativeNeutral_twist
#check CatLib.SemisimpleGrading.relativeCenter_isModular
#check CatLib.SemisimpleGrading.Crossing.comparison_unique
#check CatLib.SemisimpleGrading.Crossing.comparison_monoidal
#check CatLib.SemisimpleGrading.Crossing.comparison_mul
#check CatLib.SemisimpleGrading.Crossing.comparison_cross

-- A faithful fusion grading also gives a crossed braiding with self-dual
-- twist, even when the characteristic divides the order of the group.
#check CatLib.FusionGrading.RelativeTranslation.reverseTwist_dual
#check CatLib.FusionGrading.relativeNeutral_criterion
#check CatLib.RelativeCenter.pivotal_forget
#check CatLib.FusionGrading.relativePivotal_spherical
#check CatLib.FusionGrading.RelativeTranslation.twistDual
#check CatLib.FusionGrading.relativeNeutral_nondegenerate
#check CatLib.FusionGrading.relativeCenter_isModular

-- The action and its monoidal structure are induced by the projectors
-- for homogeneous objects of nonzero dimension.
#check CatLib.FusionGrading.RelativeTranslation.transition_idempotent
#check CatLib.FusionGrading.RelativeTranslation.transition_limit
#check CatLib.FusionGrading.RelativeTranslation.monoidal_limit
#check CatLib.FusionGrading.RelativeTranslation.halfBraiding_eq
#check CatLib.FusionGrading.RelativeTranslation.map_eq
#check CatLib.FusionGrading.RelativeTranslation.tensorator_eq
#check CatLib.FusionGrading.RelativeTranslation.unit_eq
#check CatLib.FusionGrading.RelativeTranslation.inverseMul_eq
#check CatLib.FusionGrading.RelativeTranslation.actionUnit_eq
#check CatLib.FusionGrading.RelativeTranslation.openExchange_projection
#check CatLib.FusionGrading.RelativeTranslation.enhanced_cross
