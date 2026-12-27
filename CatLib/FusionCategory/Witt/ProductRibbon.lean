/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:22:30 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ProductRibbonDescent
public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.TensorCategory.DeligneProductPremodular.Properties

/-! # Ribbon structures on braided products

A complementary pair of embeddings into a nondegenerate braided fusion
category determines the product ribbon from any two given ribbons.
On each pure tensor it is the tensor product of the two mapped twists.
No positivity is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y Z : Model k} (p : Product X Y Z)
    (r : RibbonStructure X.C) (s : RibbonStructure Y.C)

local notation "extProd" => p.F.prod p.G ⋙ tensor Z.C

/-- The two complementary embeddings exhibit the target as a Deligne product. -/
theorem isDeligneProduct : TensorCategory.IsDeligneProduct k extProd :=
  FusionImage.isDeligneProduct_pair k p.F p.G p.ff p.gg p.centralizer X.nd

omit [IsAlgClosed k] [CharZero k] in
theorem isProdBraided : TensorCategory.IsProdBraided extProd :=
  TensorCategory.isProdBraided_prod_comp_tensor p.F p.G fun V W =>
    (p.centralizer _).mp (p.G.obj_mem_essImage W) V

/-- The product ribbon obtained by extending the two twists from exterior pairs. -/
def ribbon : RibbonStructure Z.C :=
  RibbonStructure.ofTwist (p.isDeligneProduct.prodTwist r.θ s.θ)
    (TensorCategory.isRibbon_of_isDeligneProduct r.isRibbonTwist s.isRibbonTwist
      p.isDeligneProduct p.isProdBraided ((p.isDeligneProduct.eq_prodTwist_iff _ _ _).mp rfl))

/-- The product twist on a pure tensor. -/
theorem ribbon_pair (V : X.C) (W : Y.C) :
    (p.ribbon r s).θ.hom.app (p.F.obj V ⊗ p.G.obj W) =
      p.F.map (r.θ.hom.app V) ⊗ₘ p.G.map (s.θ.hom.app W) :=
  (p.isDeligneProduct.eq_prodTwist_iff r.θ s.θ _).mp rfl V W

/-- The product of two scalar twists is the scalar on the corresponding
block, including blocks whose factors need not be simple. -/
theorem ribbon_pair_scalar {V : X.C} {W : Y.C} {a b : k}
    (hV : r.θ.hom.app V = a • 𝟙 V) (hW : s.θ.hom.app W = b • 𝟙 W) :
    (p.ribbon r s).θ.hom.app (p.F.obj V ⊗ p.G.obj W) = (a * b) • 𝟙 (p.F.obj V ⊗ p.G.obj W) := by
  rw [p.ribbon_pair, hV, hW]
  exact p.isDeligneProduct.map_smul_id_smul_id a b V W

end CatLib.Witt.Product
