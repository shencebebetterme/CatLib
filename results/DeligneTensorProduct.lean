module

public import CatLib.FusionCategory.DeligneProduct

/-! # Deligne products of split semisimple categories -/

-- Over an algebraically closed field, two multifusion categories have a Deligne
-- product. Its objects are vector spaces graded by pairs of simple labels.
#check CatLib.DeligneTensorProduct.ofMultifusion

-- More generally, the construction applies to split semisimple linear abelian
-- categories with finitely many simple classes and finite-dimensional Hom spaces.
#check CatLib.DeligneTensorProduct.ofSplitSemisimple
#check CatLib.DeligneTensorProduct.ofSplitSemisimpleTensorIso

-- In every model, pairs of simple classes index all the simples. The indexed
-- representative is isomorphic to the exterior product of the input representatives.
#check CatLib.DeligneTensorProduct.simpleEquiv
#check CatLib.DeligneTensorProduct.simpleEquivRepIso

-- Suppose the category of pure tensors embeds fully faithfully into P and
-- its objects generate P under finite direct sums. When the three abelian
-- categories have all objects projective, P has the Deligne universal property.
#check CatLib.DeligneTensorProduct.ofSemisimpleGenerators

-- The exterior bifunctor agrees on pairs with the given embedding.
#check CatLib.DeligneTensorProduct.exteriorOfGeneratorsIso

-- A strong monoidal exterior functor multiplies the FP dimensions of objects.
#check CatLib.RightExactBilinearFunctor.fpDim_obj

-- Summing over the simple pairs gives the global dimension of a fusion Deligne product.
#check CatLib.DeligneTensorProduct.globalFPDim

-- For any two fusion categories, finite sums of pure pairs give a fusion model.
-- Its exterior functor is strong monoidal for the componentwise tensor product.
#check CatLib.DeligneTensorProduct.fusionProductCategory
#check CatLib.DeligneTensorProduct.ofFusion
#check CatLib.DeligneTensorProduct.ofFusionExteriorIso

-- Object and global FP dimensions multiply in this model.
#check CatLib.DeligneTensorProduct.fusionProduct_objFPDim
#check CatLib.DeligneTensorProduct.fusionProduct_globalFPDim
