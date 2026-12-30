/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:47:41 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.DeligneUniversal
public import CatLib.TensorCategory.Module.BimoduleCrossingEquivalence

public import CatLib.FusionCategory.Deligne.Nondegenerate
public import CatLib.TensorCategory.Deligne.Retracts
public import CatLib.TensorCategory.Deligne.Ribbon
public import CatLib.TensorCategory.Deligne.FPDimension

/-! # Deligne tensor products -/

/-! ## Universal property and construction -/

-- Precomposition with the exterior product identifies right-exact linear functors
-- out of C ⊠ D with separately right-exact bilinear functors on C × D. This is
-- an equivalence of categories, including natural transformations.
#check CatLib.DeligneTensorProduct
#check CatLib.DeligneTensorProduct.equivalence

-- For finite split semisimple inputs, vector spaces graded by pairs of simple
-- labels realize the Deligne product. Its simples are the exterior products of
-- simple representatives, one for each pair of classes.
#check CatLib.DeligneTensorProduct.ofSplitSemisimple
#check CatLib.DeligneTensorProduct.simpleEquiv
#check CatLib.DeligneTensorProduct.simpleEquivRepIso

/-! ## Functors on the matrix model

An additive linear functor on each factor acts on each matrix entry.
The comparison on exterior pairs is monoidal, and braided functors
induce braided functors, over any commutative ring.

Over a field, fullness can be tested when each image has a nonzero
object. Faithfulness uses nonzero source objects. For idempotent
complete additive sources, equivalence of the product functor then
detects equivalence of both factors. The statement concerns the
specified functor, so it does not assert cancellation of categories.

See [the checks with separate universes](../Tests/DeligneComparison.lean).
-/

#check CatLib.DeligneTensorProduct.matrixMap
#check CatLib.DeligneTensorProduct.matrixMapIso
#check CatLib.DeligneTensorProduct.matrixMap_full_iff
#check CatLib.DeligneTensorProduct.matrixMap_faithful_iff
#check CatLib.DeligneTensorProduct.matrixMap_retracts_iff
#check CatLib.DeligneTensorProduct.matrixMap_isEquivalence_iff
#check CatLib.DeligneTensorProduct.tensorCongr
#check CatLib.DeligneTensorProduct.braidedCongr

-- An additive functor preserves a product twist if and only if it does
-- so on pure pairs. The two products can have different Hom universes.
#check CatLib.TensorCategory.IsDeligneProduct.preservesTwist_iff
#check CatLib.DeligneTensorProduct.matrixMap_preservesTwist
#check CatLib.DeligneTensorProduct.ribbonCongr

/-! ## Fusion categories and Frobenius–Perron dimension -/

-- Over an algebraically closed field, the product of two fusion categories
-- carries a fusion structure with componentwise tensor product on exterior objects.
#check CatLib.DeligneTensorProduct.ofFusion

-- Multiplicativity on objects needs only a monoidal functor with
-- additive slices at the two units. The ground fields may differ.
#check CatLib.TensorCategory.FPdim_map_prod_of_additive

-- FPdim(X ⊠ Y) = FPdim(X) · FPdim(Y) for arbitrary objects, and
-- FPdim(C ⊠ D) = FPdim(C) · FPdim(D) for the categories themselves.
#check CatLib.DeligneTensorProduct.fusionProduct_objFPDim
#check CatLib.DeligneTensorProduct.fusionProduct_globalFPDim

/-! ## Braiding and the two tensor factors -/

-- The singleton matrices give the tensor embeddings `X ↦ X ⊠ 𝟙` and `Y ↦ 𝟙 ⊠ Y`.
#check CatLib.DeligneTensorProduct.leftFullyFaithful
#check CatLib.DeligneTensorProduct.rightFullyFaithful
#check CatLib.DeligneTensorProduct.factors_centralize
-- When `C` is nondegenerate its full centralizer is `D`.
#check CatLib.DeligneTensorProduct.right_essImage_iff
#check CatLib.DeligneTensorProduct.fusionProduct_nondegenerate

-- Universal functor and the two module actions
#check CatLib.TensorCategory.IsDeligneProduct.universal
#check CatLib.BimoduleCategory.split
