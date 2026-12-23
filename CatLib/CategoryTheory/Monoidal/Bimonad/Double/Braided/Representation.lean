/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:55:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functoriality
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Tensor
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Representing the centralizer by a single coend in a braided category -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
variable {T : C ⥤ C} (p : Universal (𝟭 C) T)
variable [BraidedCategory C] [RightRigidCategory C]

def reverse (X : C) : tensorLeft X ≅ tensorRight X :=
  NatIso.ofComponents (fun Y => (β_ Y X).symm) (by
    intro A B f
    exact braiding_inv_naturality_right X f)

def left : Centralizer T := fun X => (p.tensor X).pre (reverse X)

theorem left_part (X Y : C) :
    (left p X).part.app Y =
      (β_ Y X).inv ≫ p.part.app Y ▷ X ≫ (α_ (T.obj Y) p.obj X).hom := rfl

theorem left_map {X Y : C} (f : X ⟶ Y) : (left p).map f = p.obj ◁ f := by
  symm
  apply (left p).map_unique
  intro A
  erw [left_part,left_part,assoc,assoc,← associator_naturality_right,
    ← whisker_exchange_assoc,braiding_inv_naturality_left_assoc]
  rfl

def right : Centralizer T := fun X =>
  let q := (p.tensor X).pre (tensorLeftIsoTensorRight X)
  { obj := X ⊗ p.obj
    part := q.part.post (β_ X p.obj).inv
    bij N := by
      let e := ((β_ X p.obj).homFromEquiv (Z := N)).trans (q.equiv N)
      suffices (q.part.post (β_ X p.obj).inv).post (N := N) = e by rw [this]; exact e.bijective
      funext f
      exact Family.post_comp _ _ _ }

theorem right_part (X Y : C) :
    (right p X).part.app Y = X ◁ p.part.app Y ≫ (α_ X (T.obj Y) p.obj).inv ≫
      (β_ X (T.obj Y)).hom ▷ p.obj ≫ (α_ (T.obj Y) X p.obj).hom := by
  change ((β_ X Y).hom ≫ p.part.app Y ▷ X ≫ (α_ _ _ _).hom) ≫
    T.obj Y ◁ (β_ X p.obj).inv = _
  erw [assoc,assoc,← braiding_naturality_right_assoc,braiding_tensor_right_hom]
  simp

theorem right_map {X Y : C} (f : X ⟶ Y) : (right p).map f = f ▷ p.obj := by
  symm
  apply (right p).map_unique
  intro A
  erw [right_part,right_part,assoc,assoc,assoc,← associator_naturality_middle,
    ← comp_whiskerRight_assoc,← braiding_naturality_left,comp_whiskerRight,assoc,
    ← associator_inv_naturality_left_assoc,whisker_exchange_assoc]
  rfl

theorem centralizable_iff :
    Nonempty (Centralizer T) ↔ Limits.HasCoend (integrand (𝟭 C) T) :=
  ⟨fun ⟨P⟩ => coend_iff.mp ⟨(P (𝟙_ C)).pre (leftUnitorNatIso C).symm⟩,
   fun h => ⟨left (coend_iff.mpr h).some⟩⟩

end Braided
end CatLib.HopfDouble
