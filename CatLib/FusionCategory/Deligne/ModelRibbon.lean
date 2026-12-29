/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:16 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Deligne
public import CatLib.FusionCategory.Deligne.Goursat
public import CatLib.Modular.PositiveTwist
import CatLib.TensorCategory.MatCompletion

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

omit [IsAlgClosed k] in
theorem isDeligneProduct_purePairs [FusionCategory k A] [FusionCategory k B] :
    TensorCategory.IsDeligneProduct k (purePairs k A B) where
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X X' Y Y' :=
    ⟨TensorCategory.embeddingHomLinearEquiv k (LinearTensorProduct k A B) ⟨X,Y⟩ ⟨X',Y'⟩,
      fun _ _ => rfl⟩
  exists_biproduct M := by
    obtain ⟨n,a,b,hb,hM⟩ := TensorCategory.exists_bicone_embedding M
    exact ⟨n,fun i => (a i).left,fun i => (a i).right,b,hb,hM⟩

variable [FusionCategory k A] [FusionCategory k B] [BraidedCategory A] [BraidedCategory B]

omit [IsAlgClosed k] in
theorem isProdBraided_purePairs :
    TensorCategory.IsProdBraided (purePairs k A B) :=
  fun X X' Y Y' => Functor.LaxBraided.braided (F := purePairs k A B) (X,Y) (X',Y')

variable {A B} (r : RibbonStructure A) (s : RibbonStructure B)

/-- The ordinary product ribbon with no positivity or modularity assumption. -/
def productRibbon : RibbonStructure (FusionProduct k A B) :=
  (isDeligneProduct_purePairs k A B).ribbon (isProdBraided_purePairs k A B) r s

omit [IsAlgClosed k] in
theorem productRibbon_pair (X : A) (Y : B) :
    (productRibbon k r s).θ.hom.app ((purePairs k A B).obj (X,Y)) =
      (purePairs k A B).map (Prod.mkHom (r.θ.hom.app X) (s.θ.hom.app Y)) :=
  (isDeligneProduct_purePairs k A B).ribbon_twist (isProdBraided_purePairs k A B) r s X Y

theorem productRibbon_twist (i : SimpleClass A) (j : SimpleClass B) :
    twistScalar k (productRibbon k r s) ((ofFusion k A B).exteriorSimpleEquiv (i,j)) =
      twistScalar k r i * twistScalar k s j := by
  let := BraidedFusionCategory.ofExisting k (FusionProduct k A B)
  apply twistScalar_of_iso _ _ (pairRep k A B (i,j))
  change (productRibbon k r s).θ.hom.app ((purePairs k A B).obj (i.rep,j.rep)) = _
  rw [productRibbon_pair,← twistScalar_smul_id k r,← twistScalar_smul_id k s]
  exact (isDeligneProduct_purePairs k A B).map_smul_id_smul_id _ _ _ _

end CatLib.DeligneTensorProduct
