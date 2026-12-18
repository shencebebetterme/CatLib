/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:10:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Modules

/-! # Comonoidal polyads and fusion operators -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
open Functor.OplaxMonoidal
variable [∀ i, MonoidalCategory (C i)]

/-- Each arrow is opmonoidal, and the structure comparisons commute
with the tensor and unit maps. -/
class Comonoidal (T : Polyad C) where
  [oplax {i j : D} (a : j ⟶ i) : (T.F a).OplaxMonoidal]
  unit_tensor (i : D) (X Y : C i) :
    (T.unit i).app (X ⊗ Y) ≫ δ (T.F (𝟙 i)) X Y = (T.unit i).app X ⊗ₘ (T.unit i).app Y
  unit_one (i : D) : (T.unit i).app (𝟙_ (C i)) ≫ η (T.F (𝟙 i)) = 𝟙 _
  mul_tensor {i j k : D} (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c)
      (X Y : C k) :
    (T.mul a b p).app (X ⊗ Y) ≫ δ (T.F c) X Y =
      (T.F a).map (δ (T.F b) X Y) ≫ δ (T.F a) _ _ ≫
        ((T.mul a b p).app X ⊗ₘ (T.mul a b p).app Y)
  mul_one {i j k : D} (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c) :
    (T.mul a b p).app (𝟙_ (C k)) ≫ η (T.F c) = (T.F a).map (η (T.F b)) ≫ η (T.F a)

attribute [instance_reducible, instance] Comonoidal.oplax
attribute [reassoc] Comonoidal.unit_tensor Comonoidal.mul_tensor Comonoidal.mul_one

variable [T.Comonoidal]

instance diagBimonad (i : D) : IsBimonad (T.diag i) where
  toOplaxMonoidal := Comonoidal.oplax (T := T) (𝟙 i)
  unit_tensor := Comonoidal.unit_tensor (T := T) i
  unit_one := Comonoidal.unit_one (T := T) i
  mul_tensor := Comonoidal.mul_tensor (T := T) (𝟙 i) (𝟙 i) (Category.id_comp _)
  mul_one := Comonoidal.mul_one (T := T) (𝟙 i) (𝟙 i) (Category.id_comp _)

variable (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i}

def leftFusion (p : b ≫ a = c) (X : C j) (Y : C k) :
    (T.F a).obj (X ⊗ (T.F b).obj Y) ⟶ (T.F a).obj X ⊗ (T.F c).obj Y :=
  δ (T.F a) X _ ≫ (T.F a).obj X ◁ (T.mul a b p).app Y

def rightFusion (p : b ≫ a = c) (X : C k) (Y : C j) :
    (T.F a).obj ((T.F b).obj X ⊗ Y) ⟶ (T.F c).obj X ⊗ (T.F a).obj Y :=
  δ (T.F a) _ Y ≫ (T.mul a b p).app X ▷ (T.F a).obj Y

def LeftHopf : Prop :=
  ∀ ⦃i j k : D⦄ (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c) (X : C j) (Y : C k),
    IsIso (T.leftFusion a b p X Y)

def RightHopf : Prop :=
  ∀ ⦃i j k : D⦄ (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c) (X : C k) (Y : C j),
    IsIso (T.rightFusion a b p X Y)

/-- The unit image detects isomorphisms under left tensor product. -/
def Transitive : Prop :=
  ∀ ⦃i j : D⦄ (a : j ⟶ i), (tensorLeft ((T.F a).obj (𝟙_ (C j)))).ReflectsIsomorphisms

def Strong : Prop :=
  ∀ ⦃i j : D⦄ (a : j ⟶ i), IsIso (η (T.F a)) ∧ ∀ X Y, IsIso (δ (T.F a) X Y)

end CatLib.Polyad
