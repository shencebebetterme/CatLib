/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:16 +08:00
-/
module

public import CatLib.TensorCategory.Deligne.Ribbon
public import CatLib.FusionCategory.Deligne.Goursat
public import CatLib.Modular.PositiveTwist

/-! # Ribbon calculations on the matrix Deligne product

The singleton-family functor realizes the braided product. The exterior
simple classes therefore carry the product twists for arbitrary choices
of ribbon structures of the factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory FusionCenter
universe u
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding

variable (k : Type u) [Field k] [IsAlgClosed k] (A B : Type (u+1))
    [Category.{u} A] [Category.{u} B]

variable [FusionCategory k A] [FusionCategory k B] [BraidedCategory A] [BraidedCategory B]

variable {A B} (r : RibbonStructure A) (s : RibbonStructure B)

theorem productRibbon_twist (i : SimpleClass A) (j : SimpleClass B) :
    twistScalar k (productRibbon k r s) ((ofFusion k A B).exteriorSimpleEquiv (i,j)) =
      twistScalar k r i * twistScalar k s j := by
  let := BraidedFusionCategory.ofExisting k (FusionProduct k A B)
  apply twistScalar_of_iso _ _ (pairRep k A B (i,j))
  change (productRibbon k r s).θ.hom.app ((purePairs k A B).obj (i.rep,j.rep)) = _
  rw [productRibbon_pair,← twistScalar_smul_id k r,← twistScalar_smul_id k s]
  exact (isDeligneProduct_purePairs k A B).isBilinear.map_smul_id_smul_id _ _ _ _

end CatLib.DeligneTensorProduct
