/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.TensorCategory.Extension.BalancedPentagon
public import CatLib.CategoryTheory.Monoidal.ReassociationFunctor
public import CatLib.TensorCategory.Module.RegularColineators

/-! # A central endofunctor from a balanced move

Suppose the maps moving an object through a triple product satisfy both
balancings and both outer linearities. If a natural isomorphism of left
and right translations behaves multiplicatively, the middle balancing
supplies the missing colineator for left translation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.BalancedMove
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {H : Type*} [Category* H] [MonoidalCategory H]
    (d : (ofMonoidal H).BalancedMove) (s : d.L ≅ d.R)

/-- From left translation of a product to left translation of its second factor. -/
def middle (X Y : H) : d.L.obj (X ⊗ Y) ⟶ X ⊗ d.L.obj Y :=
  d.l X Y ≫ s.hom.app X ▷ Y ≫ d.b X Y

/-- A comparison between translations compatible with balanced multiplication. -/
def Contracts : Prop := ∀ X Y : H,
    s.hom.app (X ⊗ Y) = d.middle s X Y ≫ X ◁ s.hom.app Y ≫ d.r X Y

theorem outer_tensor (X Y Z : H) :
    d.l (X ⊗ Y) Z ≫ d.l X Y ▷ Z ≫ (α_ (d.L.obj X) Y Z).hom =
      d.L.map (α_ X Y Z).hom ≫ d.l X (Y ⊗ Z) := by
  simpa only [TensorReassociation.right, ofMonoidal, tensorHom_id] using d.left X Y Z

theorem middle_first {X X' : H} (f : X ⟶ X') (Y : H) :
    d.middle s X Y ≫ f ▷ d.L.obj Y = d.L.map (f ▷ Y) ≫ d.middle s X' Y := by
  have a := d.l_first f Y
  have c := d.b_first f Y
  simp only [TensorReassociation.right, ofMonoidal, tensorHom_id] at a c
  simp only [middle,Category.assoc]
  rw [c,← comp_whiskerRight_assoc,← s.hom.naturality,comp_whiskerRight,Category.assoc,reassoc_of% a]

theorem middle_second (X : H) {Y Y' : H} (f : Y ⟶ Y') :
    d.middle s X Y ≫ X ◁ d.L.map f = d.L.map (X ◁ f) ≫ d.middle s X Y' := by
  have a := d.l_second X f
  have c := d.b_second X f
  simp only [TensorReassociation.left, ofMonoidal, id_tensorHom] at a c
  simp only [middle,Category.assoc]
  rw [c,← whisker_exchange_assoc,reassoc_of% a]

@[reassoc] theorem mixed (X Y Z : H) :
    d.l (X ⊗ Y) Z ≫ d.middle s X Y ▷ Z ≫ (α_ X (d.L.obj Y) Z).hom =
      d.L.map (α_ X Y Z).hom ≫ d.middle s X (Y ⊗ Z) ≫ X ◁ d.l Y Z := by
  have c := d.balance₁ X Y Z
  simp only [TensorReassociation.left, TensorReassociation.right, ofMonoidal, id_tensorHom, tensorHom_id] at c
  simp only [middle,comp_whiskerRight,Category.assoc]
  rw [c,associator_naturality_left_assoc,reassoc_of% d.outer_tensor]

theorem inner_tensor (w : d.Contracts s) (X Y Z : H) :
    d.middle s (X ⊗ Y) Z ≫ (α_ X Y (d.L.obj Z)).hom =
      d.L.map (α_ X Y Z).hom ≫ d.middle s X (Y ⊗ Z) ≫ X ◁ d.middle s Y Z := by
  have c := d.balance₂ X Y Z
  simp only [TensorReassociation.left, TensorReassociation.right, ofMonoidal, id_tensorHom, tensorHom_id] at c
  rw [middle,w X Y]
  simp only [comp_whiskerRight,Category.assoc]
  rw [c,associator_naturality_middle_assoc,d.mixed_assoc]
  simp only [middle,whiskerLeft_comp,Category.assoc]

variable [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (d.b X Y)]

/-- The two invertible colineators make left translation a bimodule functor. -/
def colineators (w : d.Contracts s) : BimoduleFunctor.Colineators d.L where
  left X Y := asIso (d.l X Y) ≪≫ whiskerRightIso (s.app X) Y ≪≫ asIso (d.b X Y)
  right X Y := asIso (d.l X Y)
  left_first f Y := d.middle_first s f Y
  left_second X _ _ f := d.middle_second s X f
  right_first f Y := by simpa only [asIso_hom,TensorReassociation.right,ofMonoidal,tensorHom_id] using d.l_first f Y
  right_second X _ _ f := by simpa only [asIso_hom,TensorReassociation.left,ofMonoidal,id_tensorHom] using d.l_second X f
  left_tensor := d.inner_tensor s w
  right_tensor := d.outer_tensor
  mixed := d.mixed s

end CatLib.TensorReassociation.BalancedMove
