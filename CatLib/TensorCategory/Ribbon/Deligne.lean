/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:03:41 +08:00
-/
module

public import CatLib.TensorCategory.DeligneProductPremodular.Properties
public import CatLib.TensorCategory.Ribbon.Structure

/-! # The product ribbon structure

A braided exterior functor exhibiting the target as a Deligne product
extends two ribbon twists uniquely from the exterior pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.IsDeligneProduct
open CategoryTheory

universe v
variable {k : Type*} [Field k]
    {A B E : Type*} [Category.{v} A] [Category.{v} B] [Category.{v} E]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E]
    [MonoidalPreadditive E]
    {T : A × B ⥤ E} [T.Monoidal] (hp : IsDeligneProduct k T) (hb : IsProdBraided T)
    (r : RibbonStructure A) (s : RibbonStructure B)

/-- The ribbon with the prescribed twist on all exterior pairs. -/
def ribbon : RibbonStructure E :=
  RibbonStructure.ofTwist (hp.prodTwist r.θ s.θ)
    (isRibbon_of_isDeligneProduct r.isRibbonTwist s.isRibbonTwist hp hb
      ((hp.eq_prodTwist_iff _ _ _).mp rfl))

theorem ribbon_twist : IsProdTwist T r.θ s.θ (hp.ribbon hb r s).θ :=
  (hp.eq_prodTwist_iff _ _ _).mp rfl

end CatLib.TensorCategory.IsDeligneProduct
