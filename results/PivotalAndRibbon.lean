/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:17:53 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.ProjectedUnit
public import CatLib.TensorCategory.Pivotal.TraceIdentities
public import CatLib.TensorCategory.Pivotal.PivotalDimension
public import CatLib.TensorCategory.Pivotal.Restriction
public import CatLib.TensorCategory.Ribbon.DrinfeldComparison
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Ribbon.RibbonPivotal
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.Ribbon.NegligibleMorphisms
public import CatLib.TensorCategory.Ribbon.NegligibleIdeal
public import CatLib.FusionCategory.Center.PivotalObstruction
public import CatLib.TwoCategory.Modules.Enveloping
public import CatLib.TwoCategory.Modules.BimoduleUnit
public import CatLib.TwoCategory.Modules.WeakRestriction
public import CatLib.TwoCategory.Modules.Relative.Pivotal
public import CatLib.TwoCategory.Modules.CenterCompletion
public import CatLib.TwoCategory.StateSum.Pivotal.RibbonSpherical

/-! # Pivotal, spherical and ribbon structures

A pivot compares the identity with the double dual. A twist uses the
braiding. Their compatibility controls the trace and duality of a ribbon category.
-/

/-! ## Closing a morphism -/

-- A map `X ⟶ Xᘁᘁ` can be closed to an endomorphism of `𝟙_ C`.
-- A pivot supplies such maps naturally and compatibly with tensor product.
#check CatLib.leftQuantumTrace
#check CatLib.doubleDual
#check CatLib.PivotalStructure
#check CatLib.PivotalCategory

-- For `f : X ⟶ X` there are two pivotal traces. Closing the identity
-- gives the dimension, which can be read as a scalar in the base field.
#check CatLib.PivotalStructure.leftTrace
#check CatLib.PivotalStructure.rightTrace
#check CatLib.PivotalStructure.dim
#check CatLib.FusionCenter.pivotalDimension

/-! ## Spherical traces -/

-- Compare `p.dim X = p.dim Xᘁ` with equality of the traces of every endomorphism.
-- In a split fusion category the dimension test suffices to build a spherical category.
#check CatLib.PivotalStructure.IsSpherical
#check CatLib.PivotalStructure.IsTraceSpherical
#check CatLib.SphericalCategory
#check CatLib.SphericalFusionCategory
#check CatLib.SphericalFusionCategory.ofSplit

-- The common trace is cyclic and invariant under taking the dual morphism.
#check CatLib.SphericalCategory.trace_cyclic
#check CatLib.SphericalCategory.trace_mate

/-! ## Twists, pivots and modularity -/

-- A balancing `θ` corrects the Drinfeld isomorphism to a pivot
-- `θ ≪≫ drinfeldNatIso C`. A ribbon twist additionally respects duals.
#check CatLib.BraidedFusionCategory
#check CatLib.BraidingTwist
#check CatLib.drinfeldIso
#check CatLib.BraidingTwist.toPivotal
#check CatLib.RibbonStructure

-- Over an algebraically closed field a twist on a braided fusion category
-- is ribbon exactly when its pivot is spherical. One can also start with a pivot.
#check CatLib.BraidingTwist.isSpherical_iff_isRibbon
#check CatLib.FusionCenter.ribbonOfSphericalPivot

-- Fixing one ribbon structure identifies all choices with involutive
-- tensor automorphisms of the identity. In the multifusion case test on simples.
#check CatLib.RibbonStructure.parameterize
#check CatLib.RibbonStructure.selfInverse_iff_on_simples

-- A premodular category is ribbon fusion. Modularity adds `det S ≠ 0`.
-- The centralizer criterion is in `results.ModularCategories`.
#check CatLib.PremodularCategory
#check CatLib.RibbonFusionCategory
#check CatLib.PremodularCategory.toSphericalFusionCategory
#check CatLib.RibbonStructure.IsModular
#check CatLib.ModularFusionCategory
#check CatLib.ModularTensorCategory

-- The ribbon structure relates the Drinfeld comparison on a dual
-- to the dual of the comparison on the original object.
#check CatLib.RibbonStructure.drinfeldIso_inv_dual

/-! ## The trace quotient -/

-- The negligible quotient of an additive spherical category remains
-- additive spherical and has a nondegenerate trace pairing.
#check CategoryTheory.IsAdditiveSpherical.negligible_quotient

-- A morphism `f : X ⟶ Y` is negligible if every closure `trace (f ≫ g)`
-- vanishes. Two parallel maps agree in the quotient precisely when their
-- difference is negligible.
#check CatLib.NegligibleMorphism
#check CatLib.NegligibleObject
#check CatLib.quotient_eq_iff_negligible

-- Negligible maps are closed under tensor product and duality. A finite
-- biproduct is negligible exactly when every summand is, and the quotient
-- sends precisely the negligible objects to zero.
#check CatLib.NegligibleMorphism.tensorLeft
#check CatLib.NegligibleMorphism.rightMate
#check CatLib.negligibleObject_biproduct_iff
#check CatLib.isZero_project_iff_negligible

/-! ## Restriction and obstructions -/

-- A full tensor embedding pulls a pivot back and reflects equality of traces.
#check CatLib.PivotalStructure.restrict
#check CatLib.PivotalStructure.IsTraceSpherical.restrict

-- Any pivot induces one of charge one on the braided center.
#check CatLib.FusionCenter.pivotal_center_charge
#check CatLib.FusionCenter.no_pivot_of_center_charge

-- The relative tensor and spherical restriction in the direct bimodule model.
#check CatLib.TwoCategory.MonoidalBicategory
#check CatLib.TwoCategory.Bimodules.monoidal
#check CatLib.TwoCategory.Bimodules.tensor
#check CatLib.TwoCategory.Bimodules.unit
#check CatLib.TwoCategory.Bimodules.associator
#check CatLib.TwoCategory.Bimodules.leftUnitor
#check CatLib.TwoCategory.Bimodules.rightUnitor
#check CatLib.FiniteSemisimpleBimoduleCategory.relativePentagonCoherence
#check CatLib.FiniteSemisimpleBimoduleCategory.relativeSecondUnitCoherence
#check CatLib.FiniteSemisimpleBimoduleCategory.relativeThirdUnitCoherence
#check CatLib.FiniteSemisimpleBimoduleCategory.freeActionFullyFaithful
#check CatLib.FiniteSemisimpleBimoduleCategory.split_to_regular_id
#check CatLib.TwoCategory.StateSum.LoopDual.loopTurn
#check CatLib.TwoCategory.StateSum.LoopDual.natural_right
#check CatLib.TwoCategory.StateSum.LoopDual.MateCoherence.left_zigzag
#check CatLib.TwoCategory.StateSum.LoopPivotal
#check CatLib.TwoCategory.StateSum.LoopPivotal.ofCoherent
#check CatLib.TwoCategory.StateSum.LoopTurn.restrict_spherical_of_split
#check CatLib.TwoCategory.Bimodules.pivot_trace_spherical_at_free
#check CatLib.TwoCategory.Bimodules.pivot_trace_spherical
#check CatLib.TwoCategory.Bimodules.spherical

-- The free bimodule realizes the category as a full tensor subcategory of loops.
#check CatLib.TwoCategory.BimCat.freeActionFullyFaithful
#check CatLib.TwoCategory.BimCat.pivot
#check CatLib.TwoCategory.BimCat.spherical_of_biequivalence
#check CatLib.TwoCategory.BimCat.regularEnd
#check CatLib.TwoCategory.BimCat.simple_regular
#check CatLib.TwoCategory.StateSum.LoopTurn.loop_trace
#check CatLib.TwoCategory.BimCat.spherical_of_loopTurn
#check CatLib.TwoCategory.BimCat.spherical_of_twistCancellation
#check CatLib.TwoCategory.BimCat.spherical_of_twistCancellation_of_biequivalence
#check CatLib.TwoCategory.ModCat.center_completion_obstruction

/-! ## Automatic sphericality -/

-- One family of right duals gives both folds. The open ribbon law then
-- identifies the two cuts of each orientation by Proposition 2.2.9.
#check CatLib.TwoCategory.StateSum.Surface.RightDuals.pivotalData
#check CatLib.TwoCategory.StateSum.Surface.InvolutiveFolds.foldAdjoints
#check CatLib.TwoCategory.StateSum.Surface.PositiveNested.toNested
#check CatLib.TwoCategory.StateSum.Surface.PivotalData.traceData
#check CatLib.TwoCategory.StateSum.Surface.FoldAdjoints.SurfaceRibbon.circular
#check CatLib.TwoCategory.StateSum.Surface.Circular
#check CatLib.TwoCategory.StateSum.Surface.Circular.loop_spherical

-- Positivity and multiplicativity of sphere ratios force the front and
-- back evaluations to agree throughout a pivotal prefusion 2-category.
#check CatLib.TwoCategory.StateSum.Planar.right_gram_totallyPositive
#check CatLib.TwoCategory.StateSum.Surface.Nested.product
#check CatLib.TwoCategory.StateSum.Surface.Nested.ratio_tensor
#check CatLib.TwoCategory.StateSum.Surface.PivotalTraceData
#check CatLib.TwoCategory.StateSum.Surface.PivotalTraceData.ratio_isOfFinOrder
#check CatLib.TwoCategory.Gray.IsPrefusion.spherical_of_pivotal
#check CatLib.TwoCategory.Gray.IsPrefusion.fourClosures_of_pivotal
#check CatLib.TwoCategory.Gray.IsPrefusion.fourClosures_iff_simple_back
#check CatLib.TwoCategory.Gray.IsPrefusion.spherical
#check CatLib.TwoCategory.Gray.IsFusion.spherical
