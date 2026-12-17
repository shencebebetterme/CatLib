/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:04 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireExchange

/-! # Transporting a two-strand operator through a word

An external strand acts on one slot of a word at a time. To reach a
later slot, cross the external strand past the head and then back.
The Yang–Baxter equation allows the resulting sum to follow a permutation
of the word. These identities apply to both orientations.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

def skipSlot (X Y : C) {R : C} (d : X ⊗ R ⟶ X ⊗ R) : X ⊗ Y ⊗ R ⟶ X ⊗ Y ⊗ R :=
  exchange X Y R ≫ Y ◁ d ≫ exchange Y X R

theorem skipSlot_natural {X R S : C} (Y : C) (f : R ⟶ S)
    {d : X ⊗ R ⟶ X ⊗ R} {e : X ⊗ S ⟶ X ⊗ S} (h : X ◁ f ≫ e = d ≫ X ◁ f) :
    X ◁ Y ◁ f ≫ skipSlot X Y e = skipSlot X Y d ≫ X ◁ Y ◁ f := by
  rw [skipSlot,skipSlot,exchange_natural_assoc,← whiskerLeft_comp_assoc,h,whiskerLeft_comp,
    Category.assoc,exchange_natural,Category.assoc,Category.assoc]

theorem skipSlot_exchange (X Y Z R : C) (d : X ⊗ R ⟶ X ⊗ R) :
    X ◁ exchange Y Z R ≫ skipSlot X Z (skipSlot X Y d) =
      skipSlot X Y (skipSlot X Z d) ≫ X ◁ exchange Y Z R := by
  simp only [skipSlot,whiskerLeft_comp,Category.assoc]
  rw [exchange_braid_assoc,exchange_braid Y Z X R,← exchange_natural_assoc]

theorem skipSlot_create (X R : C) {Y Z : C} (c : 𝟙_ C ⟶ Y ⊗ Z)
    (d : X ⊗ R ⟶ X ⊗ R) :
    X ◁ create c R ≫ skipSlot X Y (skipSlot X Z d) = d ≫ X ◁ create c R := by
  simp only [skipSlot,whiskerLeft_comp,Category.assoc]
  rw [exchange_create_assoc,create_natural_assoc,← exchange_create X c R]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc,exchange_cancel,whiskerLeft_id,Category.id_comp,
    exchange_cancel,Category.comp_id]

/-- A family of operators on the first two strands, leaving the tail alone. -/
structure SlotAction (X Y : C) where
  act (R : C) : X ⊗ Y ⊗ R ⟶ X ⊗ Y ⊗ R
  natural {R S : C} (f : R ⟶ S) : X ◁ Y ◁ f ≫ act S = act R ≫ X ◁ Y ◁ f
  move (Z R : C) : exchange Z X (Y ⊗ R) ≫ X ◁ exchange Z Y R ≫ act (Z ⊗ R) =
    Z ◁ act R ≫ exchange Z X (Y ⊗ R) ≫ X ◁ exchange Z Y R

namespace SlotAction
variable {X Y Z : C} (a : SlotAction X Y)

@[reassoc] theorem pass (Z R : C) :
    X ◁ exchange Z Y R ≫ a.act (Z ⊗ R) = skipSlot X Z (a.act R) ≫ X ◁ exchange Z Y R := by
  rw [skipSlot,Category.assoc,Category.assoc,← a.move,exchange_cancel_assoc]

theorem pass' (Z R : C) :
    X ◁ exchange Y Z R ≫ skipSlot X Z (a.act R) = a.act (Z ⊗ R) ≫ X ◁ exchange Y Z R := by
  rw [← Category.comp_id (skipSlot X Z _),← whiskerLeft_id X (Z ⊗ Y ⊗ R),
    ← exchange_cancel Z Y R,whiskerLeft_comp,← Category.assoc,Category.assoc,
    ← a.pass_assoc,← whiskerLeft_comp_assoc,exchange_cancel,whiskerLeft_id,Category.id_comp]

def swap (X : C) : SlotAction X X where
  act R := exchange X X R
  natural f := exchange_natural X X f
  move Z R := (exchange_braid Z X X R).symm

def join (u : 𝟙_ C ⟶ X ⊗ Y) (v : X ⊗ Y ⟶ 𝟙_ C) : SlotAction X Y where
  act R := contract v R ≫ create u R
  natural f := by rw [contract_natural_assoc,Category.assoc,create_natural]
  move Z R := by
    rw [exchange_contract_assoc,whiskerLeft_comp,Category.assoc,exchange_create]

variable [Preadditive C] [MonoidalPreadditive C]

def zero (X Y : C) : SlotAction X Y where
  act _ := 0
  natural f := by simp
  move _ _ := by simp

def sub (a b : SlotAction X Y) : SlotAction X Y where
  act R := a.act R - b.act R
  natural f := by rw [Preadditive.comp_sub,a.natural,b.natural,Preadditive.sub_comp]
  move Z R := by
    rw [Preadditive.comp_sub,Preadditive.comp_sub,a.move,b.move,
      show Z ◁ (a.act R - b.act R) = Z ◁ a.act R - Z ◁ b.act R from
        (tensorLeft Z).map_sub,Preadditive.sub_comp]

end SlotAction
end CatLib.OrientedBrauer
