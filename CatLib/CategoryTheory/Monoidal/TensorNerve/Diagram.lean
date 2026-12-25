/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:59:24 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The tensor nerve of a monoidal category on an ordered set

Each interval carries its product, with coherent multiplication and units at
each vertex. Restricting a diagram along an order map requires no changes of
bracketing. This is useful for the cosimplicial endomorphism algebras in
Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §4.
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

variable (C I) in
/-- Coherently composable objects of a monoidal category, indexed by a preorder. -/
structure Diagram where
  edge {i j : I} : i ≤ j → C
  unit (i : I) : 𝟙_ C ≅ edge (le_refl i)
  mul {i j k : I} (a : i ≤ j) (b : j ≤ k) : edge a ⊗ edge b ≅ edge (a.trans b)
  left {i j : I} (a : i ≤ j) :
    (unit i).hom ▷ edge a ≫ (mul (le_refl i) a).hom = (λ_ (edge a)).hom
  right {i j : I} (a : i ≤ j) :
    edge a ◁ (unit j).hom ≫ (mul a (le_refl j)).hom = (ρ_ (edge a)).hom
  assoc {i j k l : I} (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) :
    (mul a b).hom ▷ edge c ≫ (mul (a.trans b) c).hom =
      (α_ (edge a) (edge b) (edge c)).hom ≫ edge a ◁ (mul b c).hom ≫ (mul a (b.trans c)).hom

namespace Diagram

attribute [reassoc] left right assoc

/-- An arrow on every interval respecting multiplication and units. -/
@[ext] structure Hom (X Y : Diagram C I) where
  app {i j : I} (a : i ≤ j) : X.edge a ⟶ Y.edge a
  unit (i : I) : (X.unit i).hom ≫ app (le_refl i) = (Y.unit i).hom
  mul {i j k : I} (a : i ≤ j) (b : j ≤ k) :
    (X.mul a b).hom ≫ app (a.trans b) = (app a ⊗ₘ app b) ≫ (Y.mul a b).hom

attribute [reassoc] Hom.unit Hom.mul

instance : Category (Diagram C I) where
  Hom := Hom
  id X := {
    app _ := 𝟙 _
    unit _ := comp_id _
    mul a b := by rw [id_tensorHom_id, id_comp, comp_id] }
  comp f g := {
    app a := f.app a ≫ g.app a
    unit i := by rw [f.unit_assoc, g.unit]
    mul a b := by rw [f.mul_assoc, g.mul, ← tensorHom_comp_tensorHom, Category.assoc] }
  id_comp f := Hom.ext (by funext _ _ _; apply Category.id_comp)
  comp_id f := Hom.ext (by funext _ _ _; apply Category.comp_id)
  assoc f g h := Hom.ext (by funext _ _ _; apply Category.assoc)

variable {X Y Z : Diagram C I}

@[simp] theorem id_app (X : Diagram C I) {i j : I} (a : i ≤ j) :
    (𝟙 X : X ⟶ X).app a = 𝟙 (X.edge a) := rfl

@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) {i j : I} (a : i ≤ j) :
    (f ≫ g).app a = f.app a ≫ g.app a := rfl

/-- Read a specified interval. -/
def interval (C : Type*) [Category* C] [MonoidalCategory C] {i j : I} (a : i ≤ j) :
    Diagram C I ⥤ C where
  obj X := X.edge a
  map f := f.app a

/-- Restrict along a monotone map, allowing repeated and omitted vertices. -/
def restrict (X : Diagram C J) (f : I →o J) : Diagram C I where
  edge a := X.edge (f.monotone a)
  unit i := X.unit (f i)
  mul a b := X.mul (f.monotone a) (f.monotone b)
  left _ := X.left _
  right _ := X.right _
  assoc _ _ _ := X.assoc _ _ _

/-- Restriction on morphisms. -/
def restriction (C : Type*) [Category* C] [MonoidalCategory C] (f : I →o J) :
    Diagram C J ⥤ Diagram C I where
  obj X := X.restrict f
  map u := {
    app a := u.app (f.monotone a)
    unit i := u.unit (f i)
    mul a b := u.mul (f.monotone a) (f.monotone b) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem restrict_comp (X : Diagram C K) (f : I →o J) (g : J →o K) :
    (X.restrict g).restrict f = X.restrict (g.comp f) := rfl

theorem restrict_id (X : Diagram C I) : X.restrict OrderHom.id = X := rfl

end Diagram

end CatLib.TensorNerve
