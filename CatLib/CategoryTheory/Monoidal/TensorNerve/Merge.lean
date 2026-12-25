/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:06:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Pair
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Inner cofaces in binary coordinates

Naturality moves the pair transformation past the multiplication of the
corresponding two edges of the source diagram.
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

omit [MonoidalCategory C] [F.Monoidal] in
@[reassoc] theorem pair_left {U V : C} (f : U ⟶ V) (W : C) :
    F.map f ▷ F.obj W ≫ s.asHom.app (V,W) =
      s.asHom.app (U,W) ≫ F.map f ▷ F.obj W := by
  have h := s.asHom.naturality (show (U,W) ⟶ (V,W) from (f,𝟙 _))
  change (F.map f ⊗ₘ F.map (𝟙 W)) ≫ _ = _ ≫ (F.map f ⊗ₘ F.map (𝟙 W)) at h
  rwa [F.map_id, tensorHom_id] at h

omit [MonoidalCategory C] [F.Monoidal] in
@[reassoc] theorem pair_right {U V : C} (f : U ⟶ V) (W : C) :
    F.obj W ◁ F.map f ≫ s.asHom.app (W,V) =
      s.asHom.app (W,U) ≫ F.obj W ◁ F.map f := by
  have h := s.asHom.naturality (show (W,U) ⟶ (W,V) from (𝟙 _,f))
  change (F.map (𝟙 W) ⊗ₘ F.map f) ≫ _ = _ ≫ (F.map (𝟙 W) ⊗ₘ F.map f) at h
  rwa [F.map_id, id_tensorHom] at h

theorem image_mul {i j k : I} (X : Diagram C I) (a : i ≤ j) (b : j ≤ k) :
    ((image F X).mul a b).hom =
      (μIso F (X.edge a) (X.edge b)).hom ≫ F.map (X.mul a b).hom := rfl

variable (t : End (three (ofMonoidal D) F))

theorem binary_one (h : ∀ U V W, t.asHom.app ((U,V),W) ≫ (μIso F U V).hom ▷ F.obj W =
    (μIso F U V).hom ▷ F.obj W ≫ s.asHom.app (U ⊗ V,W)) :
    act (δ (n := 2) 1).toOrderHom (twoEnd F s) = threeEnd F t := by
  apply (transportEnd_eq _ _ _ _).mpr
  intro X
  let a := (show (0 : Fin 4) ≤ 1 by decide)
  let b := (show (1 : Fin 4) ≤ 2 by decide)
  let c := (show (2 : Fin 4) ≤ 3 by decide)
  let Y := image F X
  change (mul3 Y a b c).hom ≫ Y.extend (le_refl 0) ((a.trans b).trans c) (le_refl 3)
      (onPair F s X (a.trans b) c) =
    t.asHom.app ((X.edge a,X.edge b),X.edge c) ≫ (mul3 Y a b c).hom
  rw [extend_self, mul3_left, Category.assoc, pair_spec, image_mul, comp_whiskerRight, Category.assoc]
  erw [pair_left_assoc, ← Category.assoc, ← h, Category.assoc]
  rw [Category.assoc]
  rfl

theorem binary_two (h : ∀ U V W, t.asHom.app ((U,V),W) ≫
    (α_ (F.obj U) (F.obj V) (F.obj W)).hom ≫ F.obj U ◁ (μIso F V W).hom =
    ((α_ (F.obj U) (F.obj V) (F.obj W)).hom ≫ F.obj U ◁ (μIso F V W).hom) ≫
      s.asHom.app (U,V ⊗ W)) :
    act (δ (n := 2) 2).toOrderHom (twoEnd F s) = threeEnd F t := by
  apply (transportEnd_eq _ _ _ _).mpr
  intro X
  let a := (show (0 : Fin 4) ≤ 1 by decide)
  let b := (show (1 : Fin 4) ≤ 2 by decide)
  let c := (show (2 : Fin 4) ≤ 3 by decide)
  let Y := image F X
  change (mul3 Y a b c).hom ≫ Y.extend (le_refl 0) (a.trans (b.trans c)) (le_refl 3)
      (onPair F s X a (b.trans c)) =
    t.asHom.app ((X.edge a,X.edge b),X.edge c) ≫ (mul3 Y a b c).hom
  rw [extend_self, mul3_right, Category.assoc, Category.assoc, pair_spec, image_mul,
    whiskerLeft_comp, Category.assoc]
  erw [pair_right_assoc]
  have p := h (X.edge a) (X.edge b) (X.edge c)
  rw [Category.assoc] at p
  rw [Category.assoc]
  erw [reassoc_of% p]
  rfl

end Low

end CatLib.TensorNerve
