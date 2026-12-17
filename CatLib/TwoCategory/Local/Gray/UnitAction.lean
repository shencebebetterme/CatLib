/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:50:44 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Unit

/-! # The canonical local action of the unit on every object

We construct the right action and holonomy by the unit and braiding
equalities. Cubical interchange, the two hexagon normalizations,
and the pseudonaturality unit law are needed to verify the pastings.
The ambient Gray monoid can have nontrivial 2-endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra
open IsIdentity
variable (G) (X : B)
local notation "I" => G.unit

/-- Right action of the unit algebra on any object. -/
def unitRightModule : (unit G).RightModule X where
  act := eqToHom (G.right_obj X)
  assoc := eqToIso (by
    simp only [RightPasting.first, RightPasting.last, MonoidStructure.α, unit, G.R_eq,
      G.L_eq, eqToHom_trans])
  right := eqToIso (by simp [Pasting.insertR, MonoidStructure.L, unit])
  pentagon := by
    apply IsIdentity.unique
    · exact ((transport _).trans (((transport _).map (G.tensoringRight I).toPseudofunctor).trans
        (transport _))).postcompose.trans (((transport _).left _).trans
          ((unitAssoc_id G).map (G.tensoringLeft X).toPseudofunctor).precompose.postcompose)
    · exact ((transport _).left _).trans
        ((IsIdentity.interchange G (G.right_obj X) (G.left_obj I)).precompose.postcompose.trans
          ((transport _).left _))
  triangle := by
    apply IsIdentity.unique
    · exact ((transport _).map (G.tensoringRight I).toPseudofunctor).postcompose
    · exact ((transport _).left _).trans
        ((unitLeft_id G).map (G.tensoringLeft X).toPseudofunctor).postcompose

namespace UnitAction
open RightModule.Loop
variable {G} {b : Braiding G}

local notation "M" => unitRightModule G X
variable (n : b.UnitNormalized)

/-- Holonomy of the unit action removes two crossings with the unit. -/
def loop (n : b.UnitNormalized) : (M).Loop b :=
  eqToIso (by rw [n.left, n.right]; simp only [unitRightModule, eqToHom_trans])

theorem assoc_id : IsIdentity (M).assoc := .transport _
theorem right_id : IsIdentity (M).right := .transport _
theorem loop_id (n : b.UnitNormalized) : IsIdentity (loop X n) := .transport _

theorem commute_id (n : b.UnitNormalized) : IsIdentity (commute M (unitBraided n)) :=
  (((unitCommutor_id n).map (G.tensoringLeft X).toPseudofunctor).right _).rebase

theorem swap_id (n : b.UnitNormalized) : IsIdentity (swap M (unitBraided n)) :=
  ((assoc_id X).left _).trans ((commute_id X n).trans (assoc_id X).symm)

theorem first_id (n : b.UnitNormalized) : IsIdentity (first M (loop X n)) :=
  (((loop_id X n).map (G.tensoringRight I).toPseudofunctor).right _).rebase

theorem actionSlide_id (n : b.UnitNormalized) : IsIdentity (actionSlide (b := b) M) := by
  unfold actionSlide
  apply IsIdentity.rebase
  apply IsIdentity.trans
  · exact ((slide b.braid (G.right_obj X) (rfl : I = I)).square
      (slide b.braid (rfl : I = I) (G.right_obj X))).right _
  · exact ((((n.S₂ _ _).right _).trans ((n.R₁ _ _).left _)).right _).right _

theorem under_id (n : b.UnitNormalized) :
    IsIdentity (productUnder M (unitBraided n)) := by
  unfold productUnder
  apply IsIdentity.trans
  · apply IsIdentity.left
    apply IsIdentity.rebase
    exact ((n.S₁ _ _).symm.right _).trans
      (((slide b.braid (G.left_obj I) (rfl : X = X)).symm.right _).rebase)
  · exact (((unitCommutor_id n).map (G.tensoringRight X).toPseudofunctor).right _).rebase

theorem over_id (n : b.UnitNormalized) : IsIdentity (productOver M (loop X n)) := by
  unfold productOver
  apply IsIdentity.trans
  · apply IsIdentity.rebase
    exact ((n.R₂ _ _).symm.right _).trans
      (((slide b.braid (rfl : X = X) (G.left_obj I)).symm.right _).rebase)
  · exact (loop_id X n).left _

theorem middle_id (n : b.UnitNormalized) : IsIdentity (middle (b := b) M) := by
  have e : IsIdentity (b.braid.slide (𝟙 I) (b.braid.atPair X I)) := by
    rw [n.right]
    exact slide b.braid (rfl : I = I) _
  exact ((((n.R₁ _ _).symm.right _).trans (e.symm.trans ((n.R₁ _ _).left _))).right _).rebase

theorem tensor (n : b.UnitNormalized) :
    RightModule.Loop.tensorLeft M (unitBraided n) (loop X n) = RightModule.Loop.tensorRight M (loop X n) := by
  apply IsIdentity.unique
  · unfold RightModule.Loop.tensorLeft
    apply IsIdentity.trans
    · apply IsIdentity.left
      apply IsIdentity.trans
      · exact ((((((assoc_id X).left _).trans (commute_id X n)).left _).left _).left _).left _
      · exact (middle_id X n).trans ((under_id X n).left _)
    · exact over_id X n
  · exact ((((actionSlide_id X n).symm.trans ((loop_id X n).left _)).left _).left _).trans
      ((first_id X n).trans (assoc_id X))

theorem action (n : b.UnitNormalized) :
    actionLeft M (unitBraided n) (loop X n) = actionRight M (unitBraided n) (loop X n) := by
  exact IsIdentity.unique ((actionSlide_id X n).trans
    ((((swap_id X n).left _).left _ |>.trans (first_id X n)).left _))
    (((loop_id X n).left _).trans (swap_id X n).symm)

/-- A genuine local module on every object, over the canonical braided algebra at the unit. -/
def localModule (n : b.UnitNormalized) : (M).Holonomy (unitBraided n) where
  hol := loop X n
  tensor := tensor X n
  action := action X n
  unit := by
    have u : IsIdentity (unitSlide (X := X) (unitBraided n)) :=
      ((b.braid.slide_id X I).square (b.braid.slide_id I X)).precompose
    exact IsIdentity.unique (((loop_id X n).left _).trans (right_id X))
      (((IsIdentity.assoc _ _ _).symm.left _).trans
        ((IsIdentity.assoc _ _ _).symm.trans ((u.right _).trans (right_id X))))

end UnitAction
end Algebra
end CatLib.TwoCategory.Gray
