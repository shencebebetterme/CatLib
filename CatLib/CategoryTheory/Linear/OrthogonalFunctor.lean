/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:05:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.OrthogonalSum

/-!
# Functors out of an orthogonal sum

An additive family `F i : D i ⥤ C` acts on the union of the components.
Faithfulness can be checked in each component separately. Fullness also
requires the images of distinct components to be orthogonal.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w u v
variable {I : Type w} {D : I → Type u} [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
    {C : Type*} [Category* C] [Preadditive C] (F : ∀ i, D i ⥤ C)

/-- Act by the corresponding functor on matching degrees and by zero elsewhere. -/
def foldMap : ∀ {X Y : OrthogonalSum D}, (X ⟶ Y) → ((F X.degree).obj X.obj ⟶ (F Y.degree).obj Y.obj)
  | ⟨i,x⟩, ⟨j,y⟩, f => by
    by_cases h : i = j
    · subst j
      exact (F i).map (f ⟨rfl⟩)
    · exact 0

theorem foldMap_same {i : I} {x y : D i}
    (f : Hom (D := D) ⟨i,x⟩ ⟨i,y⟩) :
    foldMap F (X := ⟨i,x⟩) (Y := ⟨i,y⟩) f = (F i).map (f ⟨rfl⟩) := by simp [foldMap]

theorem foldMap_ne {X Y : OrthogonalSum D} (f : X ⟶ Y) (h : X.degree ≠ Y.degree) :
    foldMap F f = 0 := by
  obtain ⟨i,x⟩ := X
  obtain ⟨j,y⟩ := Y
  change i ≠ j at h
  simp [foldMap,h]

variable [∀ i, (F i).Additive]

/-- The additive functor assembled from the individual components. -/
def fold : OrthogonalSum D ⥤ C where
  obj X := (F X.degree).obj X.obj
  map := foldMap F
  map_id := by
    rintro ⟨i,x⟩
    rw [foldMap_same]
    exact (F i).map_id x
  map_comp := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ f g
    by_cases h : i = j
    · subst j
      by_cases t : i = l
      · subst l
        rw [foldMap_same, foldMap_same, foldMap_same]
        exact (congrArg (F i).map (compose_eq f g)).trans ((F i).map_comp _ _)
      · rw [foldMap_ne F _ t, foldMap_ne F g t, comp_zero]
    · rw [foldMap_ne F f h, zero_comp]
      by_cases t : i = l
      · subst l
        rw [foldMap_same]
        exact (congrArg (F i).map (compose_zero h f g)).trans ((F i).map_zero _ _)
      · exact foldMap_ne F _ t

@[simp] theorem fold_map {i : I} {x y : D i} (f : x ⟶ y) :
    (fold F).map ((inclusion D i).map f) = (F i).map f := foldMap_same F _

instance : (fold F).Additive where
  map_add := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f g
    change foldMap F (f+g) = foldMap F f + foldMap F g
    by_cases h : i = j
    · subst j
      rw [foldMap_same, foldMap_same, foldMap_same]
      exact (F i).map_add
    · rw [foldMap_ne F _ h, foldMap_ne F f h, foldMap_ne F g h, add_zero]

instance [∀ i, (F i).Faithful] : (fold F).Faithful where
  map_injective := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f g e
    by_cases h : i = j
    · subst j
      change foldMap F f = foldMap F g at e
      rw [foldMap_same, foldMap_same] at e
      funext t
      exact (F i).map_injective e
    · rw [orthogonal f h, orthogonal g h]

/-- Orthogonality of images is sufficient for fullness. -/
theorem fold_full [∀ i, (F i).Full]
    (orth : ∀ {i j} (x : D i) (y : D j) (f : (F i).obj x ⟶ (F j).obj y), i ≠ j → f = 0) :
    (fold F).Full where
  map_surjective := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f
    by_cases h : i = j
    · subst j
      exact ⟨(inclusion D i).map ((F i).preimage f), by rw [fold_map, Functor.map_preimage]⟩
    · exact ⟨0, by rw [Functor.map_zero]; exact (orth x y f h).symm⟩

instance (k : Type*) [Semiring k] [∀ i, Linear k (D i)] [Linear k C]
    [∀ i, (F i).Linear k] : (fold F).Linear k where
  map_smul := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f r
    change foldMap F (r • f) = r • foldMap F f
    by_cases h : i = j
    · subst j
      rw [foldMap_same, foldMap_same]
      exact (F i).map_smul r _
    · rw [foldMap_ne F _ h, foldMap_ne F f h, smul_zero]

end CatLib.OrthogonalSum
