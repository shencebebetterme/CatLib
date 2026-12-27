/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:30:58 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RelativeEndExact
public import CatLib.TensorCategory.Module.ActionEnd.OrbitReconstruction

public import CatLib.TwoCategory.Modules.Relative.EndUniqueness

public import CatLib.TensorCategory.Module.RelativeUniqueness

public import CatLib.TwoCategory.Modules.Relative.EndGenerator

public import CatLib.FusionCategory.Morita.PicardSpace

public import CatLib.FusionCategory.Morita.PicardPairingAssoc
public import CatLib.FusionCategory.Morita.PicardPairingUnit

public import CatLib.TensorCategory.Module.ActionProbe
public import CatLib.TensorCategory.Module.RelativeMiddleGenerator

public import CatLib.TwoCategory.Modules.Relative.EndOuterMonoidal
public import CatLib.TensorCategory.Module.FiniteBimoduleGenerator

public import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange
public import CatLib.AlgebraicTopology.CategoricalGroup.Cylinder

public import CatLib.TwoCategory.Modules.Relative.EndBalanced

public import CatLib.TensorCategory.Module.RegularCenterPair

public import CatLib.TwoCategory.Modules.Relative.EndTensorExact

public import CatLib.FusionCategory.Morita.BrauerPicardSpace

public import CatLib.TensorCategory.Module.FiniteBimoduleCentralComparison
public import CatLib.TensorCategory.Module.FiniteBimoduleCentralExact
public import CatLib.TensorCategory.Module.FiniteRightExactBimodule
public import CatLib.FusionCategory.Morita.BrauerPicardPentagon

public import CatLib.FusionCategory.Morita.BrauerPicardCenter
public import CatLib.FusionCategory.Morita.BrauerPicardCoherence

public import CatLib.FusionCategory.Morita.RelativeProductNonzero

public import CatLib.FusionCategory.Morita.DiagrammaticCenter
public import CatLib.FusionCategory.Morita.RegularCenterPair
public import CatLib.TensorCategory.Module.FiniteBimoduleEnd

public import CatLib.FusionCategory.Dimension.MoritaCategorical
public import CatLib.FusionCategory.Morita
public import CatLib.FusionCategory.AlgebraBlocks
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Center.PositiveTransport
public import CatLib.FusionCategory.Center.MoritaOverlap
public import CatLib.FusionCategory.Center.MixedOverlap
public import CatLib.FusionCategory.Center.MixedCharacter
public import CatLib.FusionCategory.Center.TransferBlocks
public import CatLib.FusionCategory.Center.RestrictionEigen
public import CatLib.FusionCategory.Center.RestrictionExtension
public import CatLib.FusionCategory.Finiteness.InnerGram
public import CatLib.FusionCategory.ModuleCoinduction.Joint
public import CatLib.FusionCategory.Morita.BimoduleGram
public import CatLib.FusionCategory.Dimension.MixedNormalized
public import CatLib.FusionCategory.Dimension.EvaluationGram
public import CatLib.FusionCategory.Dimension.PairedEnds
public import CatLib.FusionCategory.Morita.RegularOrbit
public import CatLib.FusionCategory.Morita.RegularRestriction
public import CatLib.FusionCategory.Dimension.RegularModule
public import CatLib.FusionCategory.Finiteness.MoritaPreimage
public import CatLib.FusionCategory.Finiteness.MoritaClasses
public import CatLib.FusionCategory.Dimension.GoldenModule
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.TwoSummandAlgebra

/-! # Dual categories and categorical Morita theory

`Fun_C(M,N)` has module functors as objects and equivariant natural transformations
as morphisms. The dual tensor category uses composition in the order `F ⊗ G = F ∘ G`.
-/

open CatLib

#check ModuleFunctor
#check ModuleFunctor.Hom
#check RightExactModuleFunctor
#check DualModuleCategory
-- A linear tensor equivalence between the centers suffices for equality
-- of intrinsic dimensions in characteristic zero.
#check FusionCenter.intrinsicDim_eq_of_centerEquivalence
#check AreCategoricallyMoritaEquivalent.intrinsicDim

#check AreCategoricallyMoritaEquivalent

/-! Duality maps semisimple module classes onto the tensor equivalence
classes in the Morita class. Precomposing an action with a tensor
autoequivalence leaves its image unchanged. -/
#check SemisimpleModuleModel.restrictPerm
#check SemisimpleModuleModel.dualClass_restrict
#check SemisimpleModuleModel.range_dualClass
#check SemisimpleModuleModel.finite_moritaClass
#check SemisimpleModuleModel.card_moritaClass_le
#check AreCategoricallyMoritaEquivalent.moritaClass_eq

/-! The multiplicities of the unit in restrictions from the Drinfeld
center form a fixed vector of the normalized modular operators. -/
#check FusionCenter.Restriction.vacuum_norm
#check FusionCenter.Restriction.s_fixed
#check FusionCenter.Restriction.twist_fixed
#check FusionCenter.Restriction.spectrum
#check FusionCenter.Restriction.indicator
#check FusionCenter.Restriction.quotient_transport
#check FusionCenter.Restriction.averageUnit_scale
#check hom_gram_of_inner
#check FusionCenter.PositiveRibbon.sMatrix_map
#check FusionCenter.PositiveRibbon.twist_map
#check MoritaDualEquivalence.overlap

/-! Bimodule functor coinduction, evaluation on simple objects, and the
integral Gram factorization for twisted module endofunctors. -/
#check ModuleCoinduction.coind
#check ModuleCoinduction.homEquiv
#check ModuleCoinduction.biCoind
#check ModuleCoinduction.biHomEquiv
#check ModuleCoinduction.mixed_gram
#check ModuleCoinduction.left_gram
#check ModuleCoinduction.right_gram
#check ModuleCoinduction.gramEquiv
#check ModuleCoinduction.gram
#check TwistedHalfBraiding.equivariant_inner
#check SemisimpleModuleModel.Twisted.gram
#check FusionCenter.ModuleProjection.mixed_overlap

/-! Assemble a unital multiplication from its binary channels and
test associativity on the nonunit summands. -/
#check AlgebraBlocks.Frame.algebra
#check AlgebraBlocks.Frame.associative_iff
#check AlgebraBlocks.Frame.simple_regular

/-! A self-dual simple of dimension `φ` gives a Fibonacci fusion rule when the unit
is the only invertible. Its action pairs simple objects in every semisimple module. -/
#check fibonacci_tensor_square
#check even_module_rank_of_fibonacci
#check IsModuleFPDimension.fibonacci_partner

/-! For simple dimensions `aᵢ + bᵢ φ`, a rank-two action yields a connected
separable algebra with multiplicities `aᵢ` under a spectral hypothesis.
The dimension sums and a divisibility test give a converse. -/
#check GoldenRatio.algebra_of_rank_two
#check GoldenRatio.rank_of_algebra
#check GoldenRatio.rank_two_iff

/-! A separable algebra on `𝟙 ⊞ X` is unique up to isomorphism for a noninvertible
simple `X` whose square contains `𝟙` and `X` each with multiplicity one. -/
#check TwoSummandAlgebra.adjacent_ne
#check TwoSummandAlgebra.Splitting.nonempty_iso_of_separable

/-! The action `L(X)(m) = X ⊙ m` on a split finite semisimple module category
admits a left adjoint with `Hom(G(P),X) ≃ Nat(P,L(X))` for finite semisimple `C`. -/
#check LinearAction.isRightAdjoint

/-! If `G ⊣ F` and `C` is rigid, the adjunction lifts to
`Z_F(D) ⇄ Z(C)`. A splitting of `𝟙 → I(𝟙)` in `Z(C)` gives an equivariant
retraction for every underlying split mono whose source has a right dual. -/
#check RelativeCenter.liftAdjunction
#check RelativeCenter.splitMono_of_forget

/-! Conjugation by a linear module equivalence `T : M ≃ N` identifies
the two dual tensor categories by `F ↦ T ∘ F ∘ T⁻¹`. -/
#check ModuleEquivalence.dualEquivalence

/-! Evaluation on the regular module gives the equivalence
`Fun_C(C,M) ≌ M`, sending `F ↦ F(𝟙)` and `m ↦ (X ↦ X ⊙ m)`. -/

#check ModuleFunctor.regularEquivalence
#check ModuleFunctor.regularComparison

/-! Right translation identifies the regular dual with the reverse tensor category.
At `m`, its tensor comparison is `(m ⊗ Y) ⊗ X ≅ m ⊗ (Y ⊗ X)`. -/

#check regularMoritaDualEquivalence
#check areCategoricallyMoritaEquivalent_refl
#check areCategoricallyMoritaEquivalent_of_tensorEquivalence
#check regularDualFusion

/-! For a finite semisimple module category over rigid `C`, both adjoints of
a module endofunctor belong to the dual category. The adjunction unit and
counit supply its coevaluation and evaluation. -/

#check ModuleAdjunction.exactPairing
#check dualModuleCategoryRigid

/-! For a finite semisimple module category, `Fun_C(M,M)` is finite
multitensor. Over an algebraically closed field, a nonzero indecomposable
action gives it scalar unit and hence a finite tensor structure. -/
#check DualModuleCategory.finiteMultitensor
#check DualModuleCategory.finiteTensor

/-! Over an algebraically closed field of characteristic zero the dual is
multifusion for every finite semisimple module category. A nonzero
indecomposable action makes the unit `Id_M` simple and the dual fusion. -/
#check DualModuleCategory.multifusion
#check DualModuleCategory.fusion

/-! The dual acts by evaluation. In the double dual, `X` acts by `m ↦ X ⊙ m`.
For any nonzero semisimple module category over fusion `C`, this linear
strong monoidal functor is an equivalence. A nonzero object `s` provides
the split inclusion `𝟙 → [s,s]` used to recover translations. -/

#check DualModuleCategory.evaluationAction
#check DualModuleCategory.doubleDualAction
#check DualModuleCategory.doubleDualIsEquivalence

/-! Indecomposability forces an endomorphism of the identity module functor to act
by the same scalar on every module, giving `k ≅ End(𝟙_{C*_M})`. -/

#check dualUnitEndEquiv

/-! For a separable algebra `A`, the composition tensor on `Fun_C(C_A,C_A)`
is multifusion. Over an algebraically closed field it is fusion whenever
`C_A` is nonzero and indecomposable. -/

#check DualModuleCategory.algebraModuleMultifusion
#check DualModuleCategory.algebraModuleFusion

/-! Separability of `A` is equivalent to finite semisimplicity of
`Fun_C(C_A,C_A)`. Thus a linear module equivalence `C_A ≃ C_B` preserves
separability in both directions. -/
#check DualModuleCategory.separable_iff_semisimple
#check ModuleEquivalence.separable_iff

/-! On this dual, `FPdim_C(UF(m)) = FPdim(F) FPdim_C(Um)` and
`FPdim(Fun_C(C_A,C_A)) = FPdim(C)`. -/

#check DualModuleCategory.fpDim_evaluation
#check DualModuleCategory.evaluation_gram
#check DualModuleCategory.paired_ends
#check ModuleInternalHom.regular_of_unit_end
#check DualModuleCategory.of_regular_restriction
#check DualModuleCategory.reflectModuleEquivalence
#check SemisimpleModuleModel.moritaPreimage
#check Frobenius.Local.regular_square
#check InducedUnit.transferBlocks
#check FusionCenter.ActionProjection.action_character
#check FusionCenter.ActionProjection.mixed_character
#check DualModuleCategory.mixed_semisimple
#check DualModuleCategory.mixed_dimension
#check DualModuleCategory.globalFPDim_algebraModuleDual
/-! Categorically Morita equivalent fusion categories have
`FPdim(C) = FPdim(D)` over an algebraically closed field of any characteristic. -/
#check AreCategoricallyMoritaEquivalent.globalFPDim
/-! For an exact Morita witness, the action on simple classes is transitive
and the underlying category is finite semisimple. -/
#check MoritaDualEquivalence.indecomposable
#check MoritaDualEquivalence.finiteAbelian

/-! Evaluation at the regular module gives `Fun_C(C_A,C_B) ≌ {}_A C_B`.
The comparison `M ⊗_A F(A_A) ≅ F(M)` intertwines the `C`-action. -/

#check tensorByBimodule.bimoduleEquivalence
#check ModuleFunctor.eilenbergWatts

/-! For internal algebras, inverse bimodules implement an equivalence
`C_A ≌ C_B` by relative tensor product. -/

#check moduleEquivalenceOfBimodules
#check algebraMoritaEquivalent_iff

/-! The balanced action `(m,x) ↦ m·x` realizes `M ⊠_C C ≃ M`. Evaluation
at the unit extends each balanced functor by `m ↦ B(m,𝟙)`. -/

#check RelativeDeligneTensorProduct
#check RelativeDeligneTensorProduct.regularRight
#check RelativeDeligneTensorProduct.regularSelf
#check RelativeDeligneTensorProduct.comparison
#check RelativeDeligneTensorProduct.comparisonTensorIso

/-! A pair of module functors induces `F ⊠_C G`, characterized by the balanced
comparison `(F ⊠_C G)(m ⊠ n) ≅ F(m) ⊠ G(n)`. -/
#check RelativeDeligneTensorProduct.moduleFunctorProduct
#check RelativeDeligneTensorProduct.mapModuleFunctorsIso

/-! Changing the right module presentation transports the balanced exterior
product. For finite semisimple `M` over fusion `C`, a presentation
`M ≃ {}_A C` gives `M ⊠_C N ≃ {}_A N` for every linear left module `N`. -/
#check RelativeDeligneTensorProduct.ofRightEquivalence
#check RelativeDeligneTensorProduct.exists_leftAlgebraPresentation
#check RelativeDeligneTensorProduct.exists_of_finiteSemisimple

/-! In characteristic zero over an algebraically closed field, a semisimple
module presentation has separable algebra. For two finite semisimple
modules, the relative Deligne product is again finite semisimple. -/
#check RightModules.separable_iff_semisimple
#check RelativeDeligneTensorProduct.finiteSemisimple

/-! For an algebra `A` the exterior action `(L,n) ↦ L · n` presents
`{}_A C ⊠_C N ≃ {}_A N`. Taking `N = C_B` gives internal `(A,B)`-bimodules.
The comparison respects balanced natural transformations. -/

#check LeftActionModules.relativeDeligne
#check LeftActionModules.bimoduleComparison

/-! In a bimodule category the right translations `R_Y` form a monoidal family of
left module functors. A Morita comparison supplies both actions on its witness.
Two balanced products with their outer actions define an inverse pair, and
the regular bimodule `{}_C C_C` is its own inverse. -/

#check BimoduleCategory
#check BimoduleCategory.rightTranslations
#check MoritaDualEquivalence.bimoduleCategory
#check BimoduleTensorProduct
#check InverseBimoduleCategories
#check InverseBimoduleCategories.regular

/-! The commutative full center represents central maps `UZ ⟶ A`.
A linear tensor equivalence of Drinfeld centers forces equality of the two base FP dimensions. -/

#check FullCenter.ofFusion
#check FullCenter.homEquiv
#check FullCenter.commAlgebra
#check FullCenter.moritaAlgebraIso
#check FullCenter.algebraIso_of_morita
#check FusionCenter.globalFPDim_of_center_equivalence

/-! The full center of a module category represents maps from central
translations to the identity. It classifies indecomposable semisimple
module categories by Lagrangian algebras in the Drinfeld center. -/

#check ActionEnd.IsFullCenter
#check ActionEnd.isFullCenter_algebra
#check ActionEnd.isFullCenter_iff
#check ActionEnd.algebra_iso_of_equivalence
#check ActionEnd.algebra_iso_of_presentation
#check ActionEnd.IsFullCenter.lagrangian
#check ActionEnd.IsFullCenter.iso_iff
#check SemisimpleModuleModel.fullCenter_iso_iff
#check SemisimpleModuleModel.exists_fullCenter
#check SemisimpleModuleModel.fullCenterClass_eq_iff_isFullCenter
#check SemisimpleModuleModel.fullCenterEquiv

/-! A tensor equivalence carries the crossing of `Z` at `S` to the
crossing of `F(Z)` at `F(S)`, conjugated by the tensorator of `F`. -/
#check FusionCenter.braidedEquivalence

/-! Central translation gives `Z(C) ≃ᵇʳ Z(Fun_C(M,M))^rev` whenever
double duality holds. An exact Morita witness gives `Z(C) ≃ᵇʳ Z(B)`. -/

#check DualModuleCategory.centerEquivalence
#check MoritaDualEquivalence.braidedCenterEquivalence
#check AreCategoricallyMoritaEquivalent.equivalentCenters

/-! For `U : Z(C) → C` and its right adjoint `I`, the canonical algebra
`L = I(𝟙)` is commutative and connected. Central induction gives
`C ≃ Z(C)_L` as module categories via `V ↦ I(V)`. In characteristic
zero, `L` is Lagrangian in `Z(C)`. -/

#check FusionCenter.canonicalAlgebra
#check FusionCenter.canonicalAlgebraModules
#check FusionCenter.canonicalAlgebraModulesMonoidal
#check FusionCenter.canonicalAlgebra_dimension
#check FusionCenter.canonicalAlgebra_lagrangian

/-! For `E : Z(B) ≃ᵇʳ Z(C)`, the transported Lagrangian algebra
`E(I_B(𝟙))` in `Z(C)` recovers `B` as a linear tensor category using `⊗₋`. -/
#check FusionCenter.transportedAlgebraModules
#check HaveEquivalentCenters.exists_lagrangian_tensorEquivalence

/-! Forgetting the half-braiding of `L` yields the finite semisimple exact
`C`-module category `C_{U(L)}`. It contains a simple `s`. The objects
supported on the quotients `X ⊙ s ↠ t` form an indecomposable component. -/

#check FusionCenter.transportedUnderlying_modules
#check FusionCenter.transportedUnderlying_nonempty_simples
#check simpleActionOrbit.Component
#check simpleActionOrbit.indecomposable
#check FusionCenter.transportedModuleAction

/-! The target group of the central action is `Autᵇʳ(Z(C))`.
Its elements are linear braided autoequivalences up to monoidal natural
isomorphism and its product is composition. -/

#check BraidedAutEquivClass
#check BraidedAutEquivClass.of_eq_iff
#check BraidedAutEquivClass.of_mul


/-! For a nonzero indecomposable finite semisimple module category,
`FPdim(Fun_C(M,M)) = FPdim(C)`. With tensor equivalent centers, a dominant
comparison `B^rev → Fun_C(M,M)` therefore gives a Morita witness. -/

#check DualModuleCategory.globalFPDim
#check DualModuleCategory.exists_retract_centralTranslation
#check isEquivalence_iff_globalFPDim_of_dominant
#check morita_of_centerEquivalence_of_dominant

/-! Over an algebraically closed field of characteristic zero, fusion categories
are categorically Morita equivalent exactly when their centers are linearly
braided tensor equivalent, `C ∼ B ↔ Z(C) ≃ᵇʳ Z(B)`. -/

#check categoricallyMoritaEquivalent_iff_equivalentCenters

/-! An invertible interface has a reverse whose two balanced products realize
the regular bimodules. Its class identifies representatives by equivalences
intertwining both actions, `F(X·m·Y) ≅ X·F(m)·Y`. -/

#check BimoduleFunctor
#check BimoduleCategoryEquivalence
#check InvertibleBimoduleClass
#check InvertibleBimoduleClass.of_eq_iff
#check InvertibleBimoduleClass.regular
#check FiniteSemisimpleBimoduleCategory.regularRightProduct

-- The center actions on a nonzero bimodule category
#check CatLib.FiniteSemisimpleBimoduleCategory.exists_envelopingDual
#check CatLib.FiniteSemisimpleBimoduleCategory.centerPair_closed
#check CatLib.FiniteSemisimpleBimoduleCategory.diagrammaticPair_closed

-- Relative products and endomorphisms for finite bimodule categories
#check CatLib.FiniteSemisimpleBimoduleCategory.regular_centerPair
#check CatLib.FiniteBimoduleCategory.relativeProduct_nonzero
#check CatLib.FiniteSemisimpleBimoduleCategory.relativeProduct_nonzero
#check CatLib.FiniteBimoduleCategory.finiteEnd
#check CatLib.FiniteBimoduleCategory.endTensor_rightExact

-- The categorical Brauer–Picard group and its multiplication arrows
#check CatLib.BrauerPicard.centerEquivalence
#check CatLib.BrauerPicard.ofProduct_eq_iff
#check CatLib.BrauerPicard.ofProduct_surjective
#check CatLib.BrauerPicard.reassociation_iff
#check CatLib.BrauerPicard.unitAut

-- The center and exactness for all finite bimodule categories
#check CatLib.FiniteBimoduleCategory.finiteRightExact
#check CatLib.FiniteBimoduleCategory.composition_rightExact
#check CatLib.FiniteBimoduleCategory.centerPair_braided
#check CatLib.FiniteBimoduleCategory.centerPair_compare

-- The Brauer–Picard classifying space and its homotopy groups
#check CatLib.BrauerPicard.kanComplex
#check CatLib.BrauerPicard.pathConnected
#check CatLib.BrauerPicard.fundamentalGroup
#check CatLib.BrauerPicard.second
#check CatLib.BrauerPicard.third
#check CatLib.BrauerPicard.higher

-- Tensoring endomorphisms of general finite bimodule categories
#check CatLib.FiniteBimoduleCategory.endTensorComparison
#check CatLib.FiniteBimoduleCategory.endTensor_bilinear

-- Regular bimodule and the two central actions
#check CatLib.FiniteBimoduleCategory.regular_centerPair

-- Balancing endomorphisms over the middle center
#check CatLib.FiniteBimoduleCategory.endBalance_app
#check CatLib.FiniteBimoduleCategory.endRexBalanced

-- Tensor comparisons and diagrams on the cylinder
#check CatLib.BrauerPicard.Comparison.pull
#check CatLib.CategoricalGroup.Pentagon.Diagram.equiv
#check CatLib.CategoricalGroup.Pentagon.Diagram.exists_homotopy_iff

-- The outer actions and projective generators of bimodule endofunctors
#check CatLib.FiniteBimoduleCategory.outerComparison
#check CatLib.FiniteBimoduleCategory.outerComparison_monoidal
#check CatLib.FiniteBimoduleCategory.outerComparison_crossing
#check CatLib.FiniteBimoduleCategory.exists_free_end_generator

-- Projective generators and relative products
#check CatLib.RelativeDeligneTensorProduct.projective_middle
#check CatLib.RelativeDeligneTensorProduct.pair_separator
#check CatLib.RelativeDeligneTensorProduct.middle_rex_detection
#check CatLib.RightExactBilinearFunctor.exists_probe
#check CatLib.IsRightExactProbe.exists_leftLinear

-- Positive pairings for braided fusion categories
#check CatLib.PicardModule.positiveProduct
#check CatLib.PicardModule.positiveProduct_isModuleProduct
#check CatLib.PicardModule.toBrauerPicard
#check CatLib.PicardModule.positiveUnitIso
#check CatLib.PicardModule.IsModuleProduct.lift_assoc
#check CatLib.PicardModule.IsModuleProduct.lift_change

-- Homotopy groups of the Picard space
#check CatLib.PicardModule.fundamentalGroup
#check CatLib.PicardModule.second
#check CatLib.PicardModule.third
#check CatLib.PicardModule.higher

-- Projective generators for relative products
#check CatLib.FiniteBimoduleCategory.IsFreeEnd.endTensor_projective
#check CatLib.FiniteBimoduleCategory.IsFreeEnd.endTensor_separator

-- Uniqueness as a monoidal category over the balanced functor
#check CatLib.RelativeDeligneTensorProduct.compare_over

-- Universal property of relative composition
#check CatLib.FiniteBimoduleCategory.endTensorProduct
#check CatLib.FiniteBimoduleCategory.endTensorProduct_compatible
#check CatLib.FiniteBimoduleCategory.endTensorProduct_unique

-- Exactness of endofunctors and reconstruction across the central blocks
#check CatLib.FiniteBimoduleCategory.endTensorProduct_target_exact
#check CatLib.ActionEnd.algebra_iso_iff
