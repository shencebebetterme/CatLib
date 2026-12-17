/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:03:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IncomingCup

/-! # Sliding an outgoing strand past an incoming one -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

variable {L : C} (v : E ⊗ L ⟶ 𝟙_ C)

theorem exchange (f : D ⟶ ((X ⊗ L) ⊗ Y) ⊗ Z) :
    bend v ((f ≫ (α_ X L Y).hom ▷ Z) ≫ slide X (L ⊗ Y) Z) =
    bend v ((f ≫ (β_ L X).inv ▷ Y ▷ Z) ≫ (α_ L X Y).hom ▷ Z) ≫ slide X Y Z := by
  rw [bend,bend,Category.assoc (E ◁ _),← consume_natural,← Category.assoc (E ◁ _),
    ← whiskerLeft_comp]
  congr 2
  unfold slide
  rw [braiding_tensor_left_inv]
  monoidal

namespace Operator

theorem positive_negative (X : C) :
    Good ((positive r X).pair (negative v r)) ((negative v r).pair (positive r X))
      (β_ L X).inv ∧
    Good ((negative v r).pair (positive r X)) ((positive r X).pair (negative v r))
      (β_ L X).hom := by
  constructor
  · intro Y P U V f hf
    change P.holds ((Word.atom E).pair U) ((Word.atom X).pair V)
      (bend v ((f ≫ (α_ X L Y).hom ▷ V.obj) ≫ slide X (L ⊗ Y) V.obj)) at hf
    rw [exchange] at hf
    exact hf
  · intro Y P U V f hf
    change P.holds ((Word.atom E).pair U) ((Word.atom X).pair V)
      (bend v (((f ≫ (β_ L X).hom ▷ Y ▷ V.obj) ≫ (α_ X L Y).hom ▷ V.obj) ≫
        slide X (L ⊗ Y) V.obj))
    rw [exchange,Category.assoc f,← comp_whiskerRight,← comp_whiskerRight,Iso.hom_inv_id,
      id_whiskerRight,id_whiskerRight,Category.comp_id]
    exact hf

theorem rotation_good (X : C) :
    Good (unit r) ((incomingDual r X).pair (positive r X)) (rotationCup r.toBraidingTwist.toPivotal X) := by
  have h := (cup_good r X).comp
    (positive_negative r (pivotalCap r.toBraidingTwist.toPivotal X) X).1
  have ht := h.comp ((output_good (Framed.framing r (.atom X)).symm).whiskerLeft (incomingDual r X))
  rw [rotated_twist r,Category.assoc,← whiskerLeft_comp] at ht
  change Good _ _ (rotationCup r.toBraidingTwist.toPivotal X ≫ (Xᘁ : C) ◁
    ((r.θ.app X).hom ≫ (r.θ.app X).inv)) at ht
  rw [Iso.hom_inv_id,whiskerLeft_id,Category.comp_id] at ht
  exact ht

end Operator

end CatLib.Frobenius.Alexander
