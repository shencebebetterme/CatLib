/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:01:19 +08:00
-/
module

public import CatLib.TwoCategory.BiequivalenceCancellation
public import CatLib.TwoCategory.Diagram.Biequivalence
public import CatLib.TwoCategory.Structural

/-! # Components, dimensions and rigidity of fusion 2-categories -/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Biequivalences and change of target -/

-- For arbitrary bicategories the local test needs only representatives
-- of objects up to equivalence. A local equivalence cancels on the target.
#check TwoCategory.local_equivalence_of_representatives
#check IsBiequivalence.of_comp_local
#check IsBiequivalence.iff_of_equivalence
#check IsBiequivalence.two_of_six

-- Postcomposition with a local equivalence detects equivalence of diagrams.
-- A biequivalence induces a biequivalence for every indexing bicategory.
#check Diagram.equivalent_iff
#check Diagram.post_isBiequivalence

-- In a Gray monoid, equivalent objects give the same test for left
-- translation to be a biequivalence. Tensor invertibility suffices.
#check Gray.leftTensor_isBiequivalence_iff
#check Gray.leftTensor_comp_iff
#check Gray.leftTensor_isBiequivalence

/-! ## Marked multifusion and fusion 2-categories -/

#check Gray.IsMultifusion.transparent_iff_retract
#check Gray.IsMultifusion.centerEval_faithful
#check Gray.IsMultifusion.centerEval_dominant
#check Gray.IsMultifusion.exists_marking
#check Gray.IsMultifusion.Marking.square
#check Gray.IsMultifusion.Marking.restriction
#check Gray.WittModel.classification
#check Gray.IsMultifusion.classification
#check Gray.IsFusion.fusion_centers
#check Gray.IsFusion.classification

/-! ## Connectedness and Morita equivalence -/

-- Comparison at the unit recovers the unit component and detects connectedness.
#check Gray.IsFusion.componentReconstruction
#check Gray.IsFusion.reconstruction_iff

-- The suspension recovers a braided fusion category as loops. For connected
-- fusion input those loops classify the monoidal structure up to equivalence.
#check Suspension.exists_connected
#check Bicategory.EndCat.reverseEquivalence
#check LinearGrayCat.IsMultifusion.reconstruction
#check Gray.IsFusion.connected_iff
#check Gray.IsFusion.equivalent_iff_omega

-- Morita equivalence of separable loop algebras detects equivalence of condensates.
#check Condensation.equivalent_iff_morita

/-! ## Dimension -/

-- Dimension decomposes over components and is invariant under biequivalence.
#check TwoCategory.dimension
#check TwoCategory.dimension_eq_sum_components
#check TwoCategory.dimension_eq_zero_iff
#check Biequivalence.dimension_eq

-- Compute dimensions for fusion, module and graded models.
#check Gray.IsFusion.dimension_ne_zero
#check Gray.IsFusion.dimension_eq_one_iff_stronglyFusion
#check ModCat.dimension_eq
#check GradedTwoVect.dimension_eq

/-! ## Scalar pointed models -/

-- The finite-rank count and the power-series rigidity theorem concern scalar pointed models.
#check Structural.Rigidity.finite_bounded_rank
#check Structural.Rigidity.formal_rigidity
#check Structural.Rigidity.formal_map_rigidity

#check loopDim_arithmetic
#check componentDim_arithmetic
#check dimension_mem_maxCyclotomicReal
#check dimension_cyclotomic
