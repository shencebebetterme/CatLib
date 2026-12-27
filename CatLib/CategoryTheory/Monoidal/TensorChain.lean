/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:59:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReassociationUnit

@[expose] public section

/-! # Tensor products along chains

Associate a category to each interval, functorial multiplication to
each triangle and a natural reassociation to each tetrahedron. This
includes constant families, as well as relative tensor products of
different module categories. Neither units nor pentagons are assumed.
-/

noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe v u
/-- Tensor products of composable intervals, with reassociators. -/
structure TensorChain (ι : Type*) [Preorder ι] where
  Obj {i j : ι} (p : i ≤ j) : Type u
  [category {i j : ι} (p : i ≤ j) : Category.{v} (Obj p)]
  tensor {i j l : ι} {p : i ≤ j} {q : j ≤ l} : Obj p → Obj q → Obj (p.trans q)
  map {i j l : ι} {p : i ≤ j} {q : j ≤ l}
    {X X' : Obj p} {Y Y' : Obj q} (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y'
  map_id {i j l : ι} {p : i ≤ j} {q : j ≤ l} (X : Obj p) (Y : Obj q) :
    map (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y)
  map_comp {i j l : ι} {p : i ≤ j} {q : j ≤ l}
    {X X' X'' : Obj p} {Y Y' Y'' : Obj q} (f : X ⟶ X') (g : Y ⟶ Y')
    (a : X' ⟶ X'') (b : Y' ⟶ Y'') : map f g ≫ map a b = map (f ≫ a) (g ≫ b)
  α {i j l m : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m} (X : Obj p) (Y : Obj q) (Z : Obj r) :
    tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z)
  naturality {i j l m : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m}
    {X X' : Obj p} {Y Y' : Obj q} {Z Z' : Obj r} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    map (map f g) h ≫ α X' Y' Z' = α X Y Z ≫ map f (map g h)

namespace TensorChain

attribute [instance] category
attribute [reassoc] naturality

variable {ι : Type*} [Preorder ι] (D : TensorChain ι)
    {i j l m : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m}

abbrev left (X : D.Obj p) {Y Z : D.Obj q} (f : Y ⟶ Z) := D.map (𝟙 X) f
abbrev right {X Y : D.Obj p} (f : X ⟶ Y) (Z : D.Obj q) := D.map f (𝟙 Z)

theorem left_comp (W : D.Obj p) {X Y Z : D.Obj q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.left W (f ≫ g) = D.left W f ≫ D.left W g := by
  unfold left
  rw [D.map_comp, Category.id_comp]

theorem right_comp {X Y Z : D.Obj p} (f : X ⟶ Y) (g : Y ⟶ Z) (W : D.Obj q) :
    D.right (f ≫ g) W = D.right f W ≫ D.right g W := by
  unfold right
  rw [D.map_comp, Category.id_comp]

def tensorLeft (X : D.Obj p) (q : j ≤ l) : D.Obj q ⥤ D.Obj (p.trans q) where
  obj := D.tensor X
  map := D.left X
  map_id _ := D.map_id _ _
  map_comp := D.left_comp X

def tensorRight (Y : D.Obj q) (p : i ≤ j) : D.Obj p ⥤ D.Obj (p.trans q) where
  obj X := D.tensor X Y
  map f := D.right f Y
  map_id _ := D.map_id _ _
  map_comp f g := D.right_comp f g Y

variable {W X : D.Obj p} {Y Y' : D.Obj q} {Z Z' : D.Obj r}

@[reassoc] theorem naturality_first (f : W ⟶ X) (Y : D.Obj q) (Z : D.Obj r) :
    D.right (D.right f Y) Z ≫ D.α X Y Z = D.α W Y Z ≫ D.right f (D.tensor Y Z) := by
  simpa only [D.map_id] using D.naturality f (𝟙 Y) (𝟙 Z)

@[reassoc] theorem naturality_middle (W : D.Obj p) (f : Y ⟶ Y') (Z : D.Obj r) :
    D.right (D.left W f) Z ≫ D.α W Y' Z = D.α W Y Z ≫ D.left W (D.right f Z) :=
  D.naturality (𝟙 W) f (𝟙 Z)

@[reassoc] theorem naturality_last (W : D.Obj p) (Y : D.Obj q) (f : Z ⟶ Z') :
    D.left (D.tensor W Y) f ≫ D.α W Y Z' = D.α W Y Z ≫ D.left W (D.left Y f) := by
  simpa only [D.map_id] using D.naturality (𝟙 W) (𝟙 Y) f

@[reassoc] theorem exchange (f : W ⟶ X) (g : Y ⟶ Y') :
    D.left W g ≫ D.right f Y' = D.right f Y ≫ D.left X g := by
  unfold left right
  rw [D.map_comp, D.map_comp, Category.id_comp, Category.comp_id,
    Category.id_comp, Category.comp_id]

/-- One tensor category at every interval. -/
def constant (ι : Type*) [Preorder ι] {H : Type*} [Category* H] (A : TensorReassociation H) :
    TensorChain ι where
  Obj _ := H
  category _ := inferInstanceAs (Category H)
  tensor := A.tensor
  map := A.map
  map_id := A.map_id
  map_comp := A.map_comp
  α := A.α
  naturality := A.naturality

end TensorChain
end CatLib
