/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:50:40 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalCrossing

/-! # Two commuting actions on a module over a commutative algebra

The action precomposed with monodromy is a second right action. It
commutes with the original action in the same way as any ordinary
twist by an algebra automorphism. This does not require the algebra
to be transparent in the ambient braided category.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra

open CategoryTheory MonoidalCategory BraidedCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (A : Mon C) [IsCommMonObj A.X] (M : RightModules A.X)

local notation "L" => M.action.braidedLeftAction

/-- Moving the algebra strand around the module before the action defines
another right action, by the two hexagons and commutativity. -/
def monodromyAction : RightModuleObject A.X M.A where
  act := (β_ M.A A.X).hom ≫ L
  unit := by
    rw [braiding_naturality_right_assoc, M.action.braidedLeftAction_unit,
      braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  assoc := by
    rw [braiding_naturality_right_assoc, braiding_tensor_right_hom, comp_whiskerRight]
    simp only [Category.assoc, braiding_naturality_left_assoc, braiding_tensor_left_hom]
    rw [← M.action.braidedLeftAction_assoc, ← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]

/-- A right module morphism respects the action modified by monodromy. -/
@[reassoc] theorem monodromyAction_natural {N : RightModules A.X} (f : M ⟶ N) :
    f.f ▷ A.X ≫ (monodromyAction A N).act = (monodromyAction A M).act ≫ f.f := by
  change f.f ▷ A.X ≫ (β_ N.A A.X).hom ≫ N.action.braidedLeftAction =
    ((β_ M.A A.X).hom ≫ L) ≫ f.f
  rw [braiding_naturality_left_assoc, Category.assoc]
  exact (β_ M.A A.X).hom ≫= ((RightModules.toBraidedBimod A).map f).left_act_hom.symm

/-- This action on `M ⊗ A` sends the extra algebra factor past the
acting strand, then applies the original action on `M`. -/
def firstAction : (M.A ⊗ A.X) ⊗ A.X ⟶ M.A ⊗ A.X :=
  (α_ M.A A.X A.X).hom ≫ M.A ◁ (β_ A.X A.X).inv ≫ (α_ M.A A.X A.X).inv ≫ M.action.act ▷ A.X

/-- The second action intertwines the first action with the original one. -/
theorem firstAction_monodromy :
    firstAction A M ≫ (monodromyAction A M).act =
      (monodromyAction A M).act ▷ A.X ≫ M.action.act := by
  change firstAction A M ≫ (β_ M.A A.X).hom ≫ L =
    ((β_ M.A A.X).hom ≫ L) ▷ A.X ≫ M.action.act
  simp only [firstAction, Category.assoc, braiding_naturality_left_assoc,
    braiding_tensor_left_hom, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc, comp_whiskerRight, RightModuleObject.braidedLeftAction_middle]

/-- Twisting by an ordinary automorphism has the same intertwining property. -/
theorem firstAction_twist (f : A.X ⟶ A.X) :
    firstAction A M ≫ M.A ◁ f ≫ M.action.act = (M.A ◁ f ≫ M.action.act) ▷ A.X ≫ M.action.act := by
  have assoc : M.action.act ▷ A.X ≫ M.action.act = (α_ M.A A.X A.X).hom ≫ M.A ◁ μ[A.X] ≫ M.action.act := by
    rw [M.action.assoc, Iso.hom_inv_id_assoc]
  simp only [firstAction, Category.assoc, comp_whiskerRight]
  rw [← whisker_exchange_assoc, assoc, associator_naturality_right_assoc,
    Iso.inv_hom_id_assoc, associator_naturality_middle_assoc]
  have eq : (β_ A.X A.X).inv ≫ A.X ◁ f ≫ μ[A.X] = f ▷ A.X ≫ μ[A.X] := by
    apply (cancel_epi (β_ A.X A.X).hom).mp
    rw [Iso.hom_inv_id_assoc, ← braiding_naturality_right_assoc, IsCommMonObj.mul_comm]
  simp only [← whiskerLeft_comp_assoc, eq]

end CatLib.GaloisAlgebra
