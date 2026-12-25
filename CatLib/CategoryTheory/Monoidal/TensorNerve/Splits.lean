/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:11:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Merge
public import CatLib.CategoryTheory.Monoidal.Twisting.Third
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The five factorizations of fourfold multiplication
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
variable (X : Diagram C I) {i j k l m : I} (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) (d : l ≤ m)

theorem image_id_mul :
    (image (𝟭 C) X).mul a b = X.mul a b := by
  apply Iso.ext
  exact id_comp _

theorem image_id_mul3 : mul3 (image (𝟭 C) X) a b c = mul3 X a b c := by
  unfold mul3
  erw [image_id_mul, image_id_mul]
  rfl

theorem image_id_mul4 : mul4 (image (𝟭 C) X) a b c d = mul4 X a b c d := by
  unfold mul4
  erw [image_id_mul3, image_id_mul]
  rfl

@[reassoc] theorem mul4_last :
    (mul4 X a b c d).hom =
      (mul3 X a b c).hom ▷ X.edge d ≫ (X.mul ((a.trans b).trans c) d).hom := rfl

@[reassoc] theorem mul4_first_pair :
    (mul4 X a b c d).hom =
      (X.mul a b).hom ▷ X.edge c ▷ X.edge d ≫ (mul3 X (a.trans b) c d).hom := by
  rw [mul4_last, mul3_left, mul3_left, comp_whiskerRight, Category.assoc]

@[reassoc] theorem mul4_middle_pair :
    (mul4 X a b c d).hom =
      (α_ (X.edge a) (X.edge b) (X.edge c)).hom ▷ X.edge d ≫
        (X.edge a ◁ (X.mul b c).hom) ▷ X.edge d ≫ (mul3 X a (b.trans c) d).hom := by
  rw [mul4_last, mul3_right, mul3_left, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc]

@[reassoc] theorem mul4_last_pair :
    (mul4 X a b c d).hom =
      (α_ (X.edge a ⊗ X.edge b) (X.edge c) (X.edge d)).hom ≫
        (X.edge a ⊗ X.edge b) ◁ (X.mul c d).hom ≫ (mul3 X a b (c.trans d)).hom := by
  rw [mul4_first_pair, mul3_right, mul3_left, associator_naturality_left_assoc,
    whisker_exchange_assoc]

@[reassoc] theorem mul4_first :
    (mul4 X a b c d).hom =
      (α_ (X.edge a) (X.edge b) (X.edge c)).hom ▷ X.edge d ≫
        (α_ (X.edge a) (X.edge b ⊗ X.edge c) (X.edge d)).hom ≫
        X.edge a ◁ (mul3 X b c d).hom ≫ (X.mul a ((b.trans c).trans d)).hom := by
  rw [mul4_middle_pair, mul3_right, mul3_left, associator_naturality_middle_assoc,
    whiskerLeft_comp, Category.assoc]

end Low

end CatLib.TensorNerve
