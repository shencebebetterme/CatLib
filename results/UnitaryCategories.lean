/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:17:53 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Norm
public import CatLib.CategoryTheory.Dagger.OrthogonalSplitting
public import CatLib.TensorCategory.Unitary.Modular
public import CatLib.TensorCategory.Unitary.SimpleStandardSolution
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.FusionCategory.Dimension.PseudoUnitary
public import CatLib.FusionCategory.Unitarity.Equivalences
public import CatLib.FusionCategory.Unitarity.ModuleEquivalences
public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Diagrams
public import CatLib.FusionCategory.Unitarity.PositiveNormalization
public import CatLib.FusionCategory.Unitarity.ModuleCriterion
public import CatLib.FusionCategory.Unitarity.BimodulePresentation
public import CatLib.FusionCategory.Unitarity.DualModel
public import CatLib.FusionCategory.Unitarity.ModuleNorm
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.FusionCategory.Unitarity.Lifting.LatticeExample
public import CatLib.TwoCategory.Modules.Unitary.Diagrams
public import CatLib.TwoCategory.Modules.Unitary.Recognition

/-! # Dagger categories, unitary fusion categories and positive dimensions

Use the chosen dagger to test a morphism for unitarity. The separate
pseudo-unitarity condition compares two dimensions of a complex fusion category.
-/

/-! ## Adjoints and norms -/

-- The dagger reverses composition and satisfies `dagger (dagger f) = f`.
-- For an isomorphism `e`, unitarity means `dagger e.hom = e.inv`.
#check CatLib.DaggerCategory
#check CatLib.dagger
#check CatLib.IsUnitaryIso

-- The C*-identity gives `norm (dagger f ≫ f) = norm f ^ 2`.
-- Taking adjoints or composing with a unitary preserves the norm.
#check CatLib.CStarCategory
#check CatLib.CStarCategory.norm_dagger_comp
#check CatLib.CStarCategory.norm_dagger
#check CatLib.CStarCategory.norm_comp_unitary

-- In an idempotent-complete category with finite-dimensional endomorphisms,
-- a self-adjoint projection splits as `dagger j ≫ j` with `j ≫ dagger j = 𝟙 _`.
#check CatLib.CStarCategory.exists_orthogonal_splitting

/-! ## Standard solutions of the duality equations -/

-- The dagger preserves tensor products, and the associator and unitors
-- are unitary. A unitary fusion category uses the same complex-linear Hom spaces.
#check CatLib.UnitaryMonoidalCategory
#check CatLib.UnitaryFusionCategory
#check CatLib.UFC
#check CatLib.UnitaryFusionCategory.ofExisting

-- Taking daggers exchanges evaluation and coevaluation. A solution is standard
-- when the two closures of each `f : X ⟶ X` agree.
#check CatLib.DualitySolution.adjoint
#check CatLib.DualitySolution.cupClosure
#check CatLib.DualitySolution.capClosure
#check CatLib.DualitySolution.IsStandard

-- For a simple object, a positive rescaling of the pairing gives a standard one.
#check CatLib.DualitySolution.exists_positive_standard_rescaling
#check CatLib.DualitySolution.exists_standard

/-! ## Ribbon compatibility and positivity -/

-- A unitary ribbon structure requires unitary braiding and twist, positive
-- simple dimensions and agreement with the trace of standard solutions.
#check CatLib.RibbonStructure.HasStandardSolutions
#check CatLib.IsUnitaryRibbon
#check CatLib.UnitaryBraidedFusionCategory
#check CatLib.UnitaryRibbonFusionCategory
#check CatLib.UnitaryModularTensorCategory
#check CatLib.UMTC
#check CatLib.UnitaryModularTensorCategory.ofExisting

-- The categorical dimension sums squared norms over simple classes.
-- Pseudo-unitarity identifies this sum with the global FP dimension.
#check CatLib.squaredNormOfIso
#check CatLib.categoricalDimOfIso
#check CatLib.IsPseudoUnitary
#check CatLib.PseudoUnitaryFusionCategory

-- A pivot positive on simples computes their FP dimensions.
-- If it is also spherical, the category is pseudo-unitary.
#check CatLib.PivotalStructure.dimension_eq_fpDim_of_positive
#check CatLib.PivotalStructure.isPseudoUnitary_of_positive

/-! ## Unitary module categories -/

-- On a semisimple C*-category of finite rank, a bilinear dagger action
-- with unitary associator is exact in the acting variable. Its unit
-- acts by a functor unitarily isomorphic to the identity.
#check CatLib.Unitary.Modules.DaggerAction.of_assoc
#check CatLib.TensorCategory.isUnitaryModuleCategory_iff
#check CatLib.TensorCategory.IsUnitaryModuleCategory.unit_action

-- Positive averaging applies to every strong module functor. Polar
-- decomposition gives a unique unitary factor for each comparison.
#check CatLib.TensorCategory.unitary_lineators_of_dagger
#check CatLib.TensorCategory.exists_iso_unitary_leftLinear
#check CatLib.Unitary.Modules.existsUnique_unitary_factor

-- A nonzero indecomposable action has a connected normalized Q-system
-- presentation. Taking products deals with arbitrary finite actions.
#check CatLib.ModuleInternalHom.indecomposable_iff_dagger_presentation
#check CatLib.Unitary.Modules.Presentation.nonempty_iff
-- On the original carrier one can present a single action or two
-- commuting actions. In the bimodule case the interchange is unitary.
#check CatLib.Unitary.Modules.Presentation.exists_same_carrier
#check CatLib.Unitary.Modules.BimodulePresentation.exists_same_carrier
#check CatLib.Unitary.Modules.Presentation.change
#check CatLib.Unitary.Modules.Presentation.functors
#check CatLib.Unitary.Modules.Presentation.comparison_phase
#check CatLib.Unitary.Modules.Presentation.lift_equivalence

-- The largest pointwise norm occurs at any separator. Testing on all
-- simple classes gives the same nonnegative bounds, even in rank zero.
#check CatLib.Unitary.Modules.norm_app_separator
#check CatLib.Unitary.Modules.norm_isGreatest
#check CatLib.Unitary.Modules.norm_le_iff_simple

-- For duals, the tensor order is reversed to realize composition.
#check CatLib.Unitary.Modules.dualEquivalence
#check CatLib.Unitary.Modules.multifusionDual
#check CatLib.Unitary.Modules.unitaryDual
#check CatLib.Unitary.Modules.dualModelOfFinite
#check CatLib.Unitary.Modules.dualModel
#check CatLib.GradedHilbert.UnitaryModel.nonempty_multifusion_iff

/-! ## Coherent choices of unitary module structures -/

-- Over a unitary fusion category every finite semisimple module admits a
-- presentation on its original carrier. The forgetful biequivalence keeps
-- all module natural transformations as 2-cells.
#check CatLib.TwoCategory.UnitaryModCat.presentation_carrier
#check CatLib.TwoCategory.UnitaryModCat.cStarBicategory
#check CatLib.TwoCategory.UnitaryModCat.forget_isBiequivalence
#check CatLib.TwoCategory.UnitaryModCat.inverse_equivalences
#check CatLib.TwoCategory.UnitaryModCat.unitary_equivalence_iff

-- In a C*-bicategory, taking the phases of the unit and counit preserves
-- both adjoints. For a transformation with unitary naturality squares,
-- equivalence at each vertex yields a unitary inverse comparison.
#check CatLib.TwoCategory.CStarBicategory.normalize
#check CatLib.TwoCategory.CStarBicategory.normalize_unit
#check CatLib.TwoCategory.CStarBicategory.normalize_counit
#check CatLib.TwoCategory.UnitaryTransformation.polarIso_unitary
#check CatLib.TwoCategory.UnitaryTransformation.pointwise_iff
#check CatLib.TwoCategory.UnitaryModCat.pointwise_iff

-- A module diagram lifts with independently prescribed presentations.
-- The comparison is unique up to a unique compatible invertible modification.
#check CatLib.TwoCategory.UnitaryModCat.diagram_biequivalence
#check CatLib.TwoCategory.UnitaryModCat.diagramEvaluation_isEquivalence
#check CatLib.TwoCategory.UnitaryModCat.exists_equivalence_over
#check CatLib.TwoCategory.UnitaryModCat.existsUnique_comparison

/-! ## Tensor functors, positive normalization and diagrams -/

-- Every complex linear tensor functor between unitary fusion categories
-- is monoidally isomorphic to a unitary one. This includes braided functors.
#check CatLib.Unitary.unitary_model
#check CatLib.Unitary.replace_tensor
#check CatLib.Unitary.automatic_braiding
#check CatLib.Unitary.replace_braided_tensor
#check CatLib.Unitary.unitary_comparison
#check CatLib.Unitary.unitary_comparison_transport

-- A unique family of positive object automorphisms makes the conjugated
-- functor unitary. If the original functor preserves adjoints, the
-- family is a natural automorphism.
#check CatLib.Unitary.unique_positive_conjugation
#check CatLib.Unitary.unique_positive_normalization

-- For diagrams indexed by any bicategory, choose a unitary structure at
-- each vertex. The lifted tensor functors and monoidal isomorphisms are
-- unitary. The comparison acts by the identity functor on each vertex.
#check CatLib.Unitary.EquivalenceGroupoid.biequivalence
#check CatLib.Unitary.EquivalenceGroupoid.diagram_biequivalence
#check CatLib.Unitary.EquivalenceGroupoid.unitaryDiagram
#check CatLib.Unitary.EquivalenceGroupoid.simultaneous_comparison

/-! ## Equivalences and the infinite-rank obstruction -/

#check CatLib.Unitary.replace_equivalence
#check CatLib.Unitary.unique_over
#check CatLib.Unitary.replace_braided_equivalence
#check CatLib.Unitary.Modules.replace_equivalence

-- In infinite rank the positive part can be essential. For abelian gradings
-- symmetry of the absolute values is necessary and sufficient to remove it.
#check CatLib.Unitary.polar_representatives
#check CatLib.MultiplierGauge.exists_positive_gauge
#check CatLib.TensorCategory.VecG.unitarizable_iff
#check CatLib.TensorCategory.VecG.infinite_simpleClass
#check CatLib.TensorCategory.VecG.lattice_obstruction
