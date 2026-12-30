/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:40:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BraidedTensorProduct
public import CatLib.CategoryTheory.Linear.MatrixBraiding
public import CatLib.CategoryTheory.Monoidal.UnitSections
public import CatLib.TensorCategory.Deligne.Factors
public import CatLib.FusionCategory.DeligneProduct
public import CatLib.FusionCategory.Dimension.Dominant

/-! # Tensor factors in the fusion Deligne product

We use the matrix model. The embeddings `X ↦ X ⊠ 𝟙` and `Y ↦ 𝟙 ⊠ Y`
are fully faithful since the other tensor unit has scalar endomorphisms.
They preserve the componentwise braiding whenever both factors are braided.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct
namespace CatLib.DeligneTensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
  [FusionCategory k C] [FusionCategory k D]

variable [BraidedCategory C] [BraidedCategory D]

/-- The matrix braiding extends to the abelian universal bifunctor by its comparison
with the singletons. -/
instance : (ofFusion k C D).tensor.obj.Braided := by
  exact { (inferInstance : (ofFusion k C D).tensor.obj.Monoidal) with
    braided := (Functor.LaxBraided.ofNatIso (ofFusionExteriorIso k C D).symm).braided }

end CatLib.DeligneTensorProduct
