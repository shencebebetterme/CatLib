/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:05:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.First
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Two adjacent inputs inside a longer string

Multiplication of the two edges intertwines a cochain in pair coordinates
with its transport to the combined edge.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
open CategoryTheory.Functor.Monoidal
variable (F : C ⥤ D) [F.Monoidal] (s : End (two (ofMonoidal D) F))
variable (X : Diagram C I) {i j k l : I} (a : i ≤ j) (b : j ≤ k) (c : k ≤ l)

def onPair : F.obj (X.edge (a.trans b)) ⟶ F.obj (X.edge (a.trans b)) :=
  ((image F X).mul a b).inv ≫ s.asHom.app (X.edge a,X.edge b) ≫ ((image F X).mul a b).hom

@[reassoc] theorem pair_spec :
    ((image F X).mul a b).hom ≫ onPair F s X a b =
      s.asHom.app (X.edge a,X.edge b) ≫ ((image F X).mul a b).hom := by
  rw [onPair, Iso.hom_inv_id_assoc]

omit [MonoidalCategory C] [F.Monoidal] in
@[reassoc] theorem mul3_right (Y : Diagram D I) :
    (mul3 Y a b c).hom =
      (α_ (Y.edge a) (Y.edge b) (Y.edge c)).hom ≫
        Y.edge a ◁ (Y.mul b c).hom ≫ (Y.mul a (b.trans c)).hom := Y.assoc a b c

omit [MonoidalCategory C] [F.Monoidal] in
@[reassoc] theorem mul3_left (Y : Diagram D I) :
    (mul3 Y a b c).hom = (Y.mul a b).hom ▷ Y.edge c ≫ (Y.mul (a.trans b) c).hom := rfl

variable (t : End (three (ofMonoidal D) F))

theorem binary_zero (h : ∀ U V W, t.asHom.app ((U,V),W) ≫
    (α_ (F.obj U) (F.obj V) (F.obj W)).hom =
    (α_ (F.obj U) (F.obj V) (F.obj W)).hom ≫ F.obj U ◁ s.asHom.app (V,W)) :
    act (δ (n := 2) 0).toOrderHom (twoEnd F s) = threeEnd F t := by
  apply (transportEnd_eq _ _ _ _).mpr
  intro X
  let a := (show (0 : Fin 4) ≤ 1 by decide)
  let b := (show (1 : Fin 4) ≤ 2 by decide)
  let c := (show (2 : Fin 4) ≤ 3 by decide)
  let Y := image F X
  change (mul3 Y a b c).hom ≫ Y.extend a (b.trans c) (le_refl 3) (onPair F s X b c) =
    t.asHom.app ((X.edge a,X.edge b),X.edge c) ≫ (mul3 Y a b c).hom
  rw [extend, append_self, mul3_right, Category.assoc, Category.assoc, mul_prepend,
    ← whiskerLeft_comp_assoc, pair_spec, whiskerLeft_comp, Category.assoc,
    ← Category.assoc (t.asHom.app _)]
  erw [h, Category.assoc]
  rfl

theorem binary_three (h : ∀ U V W, t.asHom.app ((U,V),W) =
    s.asHom.app (U,V) ▷ F.obj W) :
    act (δ (n := 2) 3).toOrderHom (twoEnd F s) = threeEnd F t := by
  apply (transportEnd_eq _ _ _ _).mpr
  intro X
  let a := (show (0 : Fin 4) ≤ 1 by decide)
  let b := (show (1 : Fin 4) ≤ 2 by decide)
  let c := (show (2 : Fin 4) ≤ 3 by decide)
  let Y := image F X
  change (mul3 Y a b c).hom ≫ Y.extend (le_refl 0) (a.trans b) c (onPair F s X a b) =
    t.asHom.app ((X.edge a,X.edge b),X.edge c) ≫ (mul3 Y a b c).hom
  rw [extend, prepend_self, mul3_left, Category.assoc, mul_append,
    ← comp_whiskerRight_assoc, pair_spec, comp_whiskerRight, Category.assoc, h]
  rfl

end Low

end CatLib.TensorNerve
