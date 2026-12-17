/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:48:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.OrthogonalSum

/-! # Componentwise endofunctors of an orthogonal sum

A family `F i : D i ⥤ D i` preserving zero arrows acts on the orthogonal
sum without changing any degree. On a homogeneous map it acts by `F i`.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {I : Type w} {D : I → Type u} [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
    (F : ∀ i, D i ⥤ D i) [∀ i, (F i).PreservesZeroMorphisms]

/-- Apply the supplied endofunctor in each degree. -/
def componentwise : OrthogonalSum D ⥤ OrthogonalSum D where
  obj X := ⟨X.degree,(F X.degree).obj X.obj⟩
  map {X Y} f e := by
    obtain ⟨i,x⟩ := X
    obtain ⟨j,y⟩ := Y
    obtain ⟨e⟩ := e
    change i = j at e
    subst j
    exact (F i).map (f ⟨rfl⟩)
  map_id := by
    rintro ⟨i,x⟩
    funext e
    exact (F i).map_id x
  map_comp := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ f g
    funext e
    obtain ⟨e⟩ := e
    change i = l at e
    subst l
    by_cases h : i = j
    · subst j
      change (F i).map (compose f g ⟨rfl⟩) = compose (D := D) (X := ⟨i,(F i).obj x⟩)
        (Y := ⟨i,(F i).obj y⟩) (Z := ⟨i,(F i).obj z⟩) _ _ ⟨rfl⟩
      rw [compose_eq, compose_eq, (F i).map_comp]
      rfl
    · change (F i).map (compose f g ⟨rfl⟩) = compose (D := D) (X := ⟨i,(F i).obj x⟩)
        (Y := ⟨j,(F j).obj y⟩) (Z := ⟨i,(F i).obj z⟩) _ _ ⟨rfl⟩
      rw [compose_zero h, compose_zero h, Functor.map_zero]

instance : (componentwise F).PreservesZeroMorphisms where
  map_zero := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    funext e
    obtain ⟨e⟩ := e
    change i = j at e
    subst j
    exact (F i).map_zero x y

/-- On an arrow in the original category `D i`, the extension acts by `F i`. -/
theorem map_inclusion {i : I} {x y : D i} (f : x ⟶ y) :
    (componentwise F).map ((inclusion D i).map f) = (inclusion D i).map ((F i).map f) := rfl

end CatLib.OrthogonalSum
