/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:27:28 +08:00
-/
module

public import CatLib.QuantumTopology.Gray
public import CatLib.QuantumTopology.Semisimple
public import CatLib.TwoCategory.Gray.ExchangeForward
public import CatLib.TwoCategory.Fusion
public import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence

/-! # The one-object Gray category of a linear Gray monoid

The objects of the monoid become 1-cells. Tensoring on either side is a
strict linear 2-functor. The comparison keeps all three levels of cells
and the specified exchange isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory HigherFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe w u

variable (k : Type w) [Field k] (B : Type u) [Bicategory.{u,u} B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [LocallyFiniteSemisimple k B]

/-- Bundle the original locally finite semisimple 2-category. -/
def linearTwoCat : LinearTwoCat.{w,u} k where
  Obj := B
  locallyLinear := LocallyFiniteSemisimple.bicategoryLocallyLinear k

namespace TensorLinear

variable {k B} {G : MonoidStructure B} (h : TensorLinear k G)

def left (A : B) : LinearTwoFun (linearTwoCat k B) (linearTwoCat k B) (G.obj A) where
  map := G.leftAction A
  linear X Y := ⟨h.left_add A X Y, h.left_linear A X Y⟩
  map_id := G.map_id_id A
  map_comp := G.L_comp A
  map_whiskerLeft := map_whiskerLeft (G.tensoringLeft A)
  map_whiskerRight := map_whiskerRight (G.tensoringLeft A)

def right (A : B) : LinearTwoFun (linearTwoCat k B) (linearTwoCat k B) (fun X => G.obj X A) where
  map := G.rightAction A
  linear X Y := ⟨h.right_add A X Y, h.right_linear A X Y⟩
  map_id X := G.map_id_id X A
  map_comp f g := G.R_comp f g A
  map_whiskerLeft := map_whiskerLeft (G.tensoringRight A)
  map_whiskerRight := map_whiskerRight (G.tensoringRight A)

/-- A linear Gray monoid as a linear Gray category on one object. -/
def grayCat : LinearGrayCat.{w,u} k (Fin 1) where
  hom _ _ := linearTwoCat k B
  unit _ := G.unit
  tensor := G.obj
  tensor_assoc := G.assoc_obj
  unit_tensor := G.left_obj
  tensor_unit := G.right_obj
  left := h.left
  right := h.right
  left_unit := G.leftAction_unit
  right_unit := G.rightAction_unit
  left_tensor := G.leftAction_leftAction
  right_tensor := G.rightAction_rightAction
  left_right := G.leftAction_rightAction
  interchange := G.interchanger
  interchange_natural_left := G.exchange_natural_left
  interchange_natural_right := G.exchange_natural_right
  interchange_comp_left := G.exchange_comp_left
  interchange_comp_right := G.exchange_comp_right
  left_interchange {_ _ _ _} c {_ _ _ _} f g := G.exchange_tensorLeft c f g
  right_interchange {_ _ _ _} c {_ _ _ _} f g := G.exchange_tensorRight c f g
  middle_interchange {_ _ _ _} c {_ _ _ _} f g := G.exchange_middle c f g

@[simp] theorem interchange {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X') :
    h.grayCat.interchange (i := 0) (j := 0) (l := 0) f g = G.interchanger f g := rfl

/-- The classification writes the two members of a dual pair in the
opposite order. It asks for both zigzags in the direction of the identity. -/
theorem hasDuals (d : G.HasDuals) : h.grayCat.HasDuals := by
  intro i j X
  obtain ⟨Y,⟨a⟩⟩ := d.left X
  obtain ⟨Z,⟨b⟩⟩ := d.right X
  exact ⟨⟨Y,a.ev,a.coev,⟨a.zagIso.symm⟩,⟨a.zigIso⟩⟩,
    Z,b.ev,b.coev,⟨b.zagIso.symm⟩,⟨b.zigIso⟩⟩

end TensorLinear
end CatLib.TwoCategory.Gray
