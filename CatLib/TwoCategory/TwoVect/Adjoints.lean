/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:59:45 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Basic
public import CatLib.TwoCategory.Adjoints
public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.TensorCategory.Module.DualRigidity
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-! # Adjoints of 1-cells in 2Vect

Finite representability supplies both adjoints. Their linearity is a
consequence of the adjunction, and semisimplicity gives right exactness.
The triangle identities are the usual functor adjunction identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Limits
universe v u w
variable {k : Type w} [Field k] {X Y : TwoVect.{v,u} k}

/-- Lift the unit, counit and both triangle identities of an ordinary adjunction. -/
def adjunction {F : X ⟶ Y} {G : Y ⟶ X} (a : F.obj ⊣ G.obj) :
    Bicategory.Adjunction F G where
  unit := cell a.unit
  counit := cell a.counit
  left_triangle := ObjectProperty.hom_ext _ (congrArg Cat.Hom₂.toNatTrans a.toCat.left_triangle)
  right_triangle := ObjectProperty.hom_ext _ (congrArg Cat.Hom₂.toNatTrans a.toCat.right_triangle)

/-- A 1-cell has a right adjoint obtained by representing `Hom(F(-),y)`. -/
def rightAdjointData (F : X ⟶ Y) :
    Σ G : Y ⟶ X, Bicategory.Adjunction F G := by
  letI : PreservesFiniteColimits F.obj := F.property.1
  letI : F.obj.IsLeftAdjoint := FiniteRightAdjoint.isLeftAdjoint k F.obj
  let a := Adjunction.ofIsLeftAdjoint F.obj
  let U := F.obj.rightAdjoint
  letI : U.IsRightAdjoint := a.isRightAdjoint
  letI : U.Additive := Functor.additive_of_preserves_binary_products _
  letI : U.Linear k := ModuleAdjunction.rightAdjoint_kLinear k a
  exact ⟨homOf U, adjunction (F := F) (G := homOf U) a⟩

/-- A 1-cell has a left adjoint obtained by corepresenting `Hom(y,F(-))`. -/
def leftAdjointData (F : X ⟶ Y) :
    Σ G : Y ⟶ X, Bicategory.Adjunction G F := by
  letI : F.obj.IsRightAdjoint := Semisimple.isRightAdjoint k F.obj X.semisimple
  let a := Adjunction.ofIsRightAdjoint F.obj
  let U := F.obj.leftAdjoint
  letI : U.IsLeftAdjoint := a.isLeftAdjoint
  let G : Y ⟶ X := ⟨U, inferInstanceAs (PreservesFiniteColimits U),
    ModuleAdjunction.leftAdjoint_kLinear k a⟩
  exact ⟨G, adjunction (F := G) (G := F) a⟩

instance hasAdjoints : HasAdjoints (TwoVect.{v,u} k) where
  isLeftAdjoint F := Bicategory.IsLeftAdjoint.mk (rightAdjointData F).2
  isRightAdjoint F := Bicategory.IsRightAdjoint.mk (leftAdjointData F).2

end CatLib.TwoCategory.TwoVect
