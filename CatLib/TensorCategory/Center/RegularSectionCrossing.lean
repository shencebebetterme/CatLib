/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:44:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.EnvelopingCenter
public import CatLib.TensorCategory.Center.DeligneExterior
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The two central translations on the regular bimodule

The left factor of the enveloping category acts by left translation, which
is identified with right translation via the given half-braiding. The second
factor already acts by right translation. These identifications respect both
lineators of the regular bimodule, as required in EGNO 8.6.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SandwichLineator
variable {C : Type*} [Category* C] [MonoidalCategory C]
local notation "A" => C × Cᴹᵒᵖ
local notation "ZC" => Center C × Center Cᴹᵒᵖ

/-- Underlying pair of a pair of central objects. -/
abbrev underlying (P : ZC) : A := (P.1.1, P.2.1)

/-- The left-hand factor of the center of the enveloping category. -/
abbrev leftCenter (Z : Center C) : ZC := (Z, 𝟙_ (Center Cᴹᵒᵖ))

/-- The right-hand factor, with half-braiding inverted on passage to the opposite. -/
abbrev rightCenter (Z : Center C) : ZC := (𝟙_ (Center C), CenterOpposite.obj Z)

local notation "W" => BimoduleFunctor.regularCenter C

theorem regularLeft (Z : Center C) (X m : C) :
    leftMap ((W).obj Z).unmop X m = (α_ X m Z.1).inv := rfl

theorem regularRight (Z : Center C) (Y m : C) :
    rightMap ((W).obj Z).unmop Y m =
      (α_ m Z.1 Y).hom ≫ m ◁ (Z.2.β Y).hom ≫ (α_ m Y Z.1).inv := by
  apply (cancel_epi (Functor.OplaxLeftLinear.δₗ ((W).obj Z).unmop.toFunctor (mop Y) m)).mp
  rw [show (Functor.OplaxLeftLinear.δₗ ((W).obj Z).unmop.toFunctor (mop Y) m) ≫
      rightMap ((W).obj Z).unmop Y m = 𝟙 _ from
    (μₗIso ((W).obj Z).unmop.toFunctor (mop Y) m).inv_hom_id,
    BimoduleFunctor.regularCenter_rightLineator]
  simp

/-- The translation by a central pair crosses a test pair by passing
between the two ways to reassociate the regular action. -/
def pureCross (P : ZC) (Q : A) (m : C) :
    sandwich Q (sandwich (underlying P) m) ≅ sandwich (underlying P) (sandwich Q m) :=
  (sandwichAssoc Q (underlying P) m).symm ≪≫
    ((whiskerRightIso (P.1.2.β Q.1).symm m) ⊗ᵢ (P.2.2.β Q.2).symm.unmop) ≪≫
    sandwichAssoc (underlying P) Q m

/-- The square comparing the translation and the simultaneous lineator
of the corresponding right translation. -/
def Compatible (P : ZC) (Z : Center C) (a : ∀ m, sandwich (underlying P) m ≅ m ⊗ Z.1) : Prop :=
  ∀ (Q : A) (m : C), (pureCross P Q m).hom ≫ (a (sandwich Q m)).hom =
    (Q.1 ◁ (a m).hom) ▷ Q.2.unmop ≫ ((ofBimodule ((W).obj Z).unmop).iso Q m).hom

/-- Identify the action of a left central object with right translation. -/
def leftTranslation (Z : Center C) (m : C) :
    sandwich (underlying (leftCenter Z)) m ≅ m ⊗ Z.1 := ρ_ _ ≪≫ Z.2.β m

/-- Identify the action of a right central object with right translation. -/
def rightTranslation (Z : Center C) (m : C) :
    sandwich (underlying (rightCenter Z)) m ≅ m ⊗ Z.1 := whiskerRightIso (λ_ m) Z.1

theorem left_compatible (Z : Center C) : Compatible (leftCenter Z) Z (leftTranslation Z) := by
  rintro ⟨X, ⟨Y⟩⟩ m
  change (pureCross (leftCenter Z) (X,mop Y) m).hom ≫
    ((ρ_ _).hom ≫ (Z.2.β ((X ⊗ m) ⊗ Y)).hom) =
      (X ◁ ((ρ_ _).hom ≫ (Z.2.β m).hom)) ▷ Y ≫
        leftMap ((W).obj Z).unmop X m ▷ Y ≫ rightMap ((W).obj Z).unmop Y (X ⊗ m)
  rw [regularLeft, regularRight, Z.2.monoidal, Z.2.monoidal]
  simp only [pureCross, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, whiskerRightIso_hom]
  rw [Category.assoc, Iso.inv_comp_eq, Category.assoc]
  change ((Z.2.β X).inv ▷ m ⊗ₘ ((λ_ Y).hom ≫ (ρ_ Y).inv)) ≫ _ = _
  rw [← cancel_epi ((Z.2.β X).hom ▷ m ⊗ₘ ((ρ_ Y).hom ≫ (λ_ Y).inv)),
    ← Category.assoc, tensorHom_comp_tensorHom, ← comp_whiskerRight, Iso.hom_inv_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    id_whiskerRight, tensorHom_id, Category.id_comp]
  simp only [sandwichAssoc, underlying, leftCenter, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, sandwich]
  monoidal

theorem right_compatible (Z : Center C) : Compatible (rightCenter Z) Z (rightTranslation Z) := by
  rintro ⟨X, ⟨Y⟩⟩ m
  change (pureCross (rightCenter Z) (X,mop Y) m).hom ≫ ((λ_ _).hom ▷ Z.1) =
      (X ◁ ((λ_ m).hom ▷ Z.1)) ▷ Y ≫
        leftMap ((W).obj Z).unmop X m ▷ Y ≫ rightMap ((W).obj Z).unmop Y (X ⊗ m)
  rw [regularLeft, regularRight]
  change ((sandwichAssoc (X,mop Y) (rPair Z.1) m).inv ≫
    (((ρ_ X).hom ≫ (λ_ X).inv) ▷ m ⊗ₘ (Z.2.β Y).hom) ≫
      (sandwichAssoc (rPair Z.1) (X,mop Y) m).hom) ≫ _ = _
  simp only [sandwichAssoc, rPair, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  monoidal

end SandwichLineator
end CatLib.InternalHochschild
