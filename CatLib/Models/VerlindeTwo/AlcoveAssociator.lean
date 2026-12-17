/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:39:51 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.AssociatorEntry
public import CatLib.Models.VerlindeTwo.FusionTrees

/-! # The threefold comparison on the alcove

The matrix entries computed on quantum intertwiners determine the
whole associator, since the left and right paths are biproduct bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory MonoidalCategory
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c : Weight)

theorem associator_on_alcove :
    (leftCoordinates hq a b c).hom ≫ (projectedAssoc hq a b c).hom =
      (α_ (V hq a) (V hq b) (V hq c)).hom ≫ (rightCoordinates hq a b c).hom := by
  apply (cancel_epi (leftCoordinates hq a b c).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply left_jointly_epi hq a b c
  intro u d hu hd
  apply right_jointly_mono hq a b c
  intro v e hv he
  have l : channelInc hq u c d ≫ appendInc hq a b c u ≫ (leftCoordinates hq a b c).inv =
      embed hq u c d ≫ embed hq a b u ▷ V hq c := by
    rw [← Category.assoc, ← leftCoordinates_embed, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [rightCoordinates_extract, ← Category.assoc (appendInc hq a b c u)
    (leftCoordinates hq a b c).inv, ← Category.assoc (channelInc hq u c d)
      (appendInc hq a b c u ≫ (leftCoordinates hq a b c).inv), l, Category.assoc]
  exact (associator_entry hq a b c d e u v hu hd hv he).symm

end CatLib.VerlindeTwo.Summand
