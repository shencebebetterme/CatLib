/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:25:38 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Equivalence

/-!
# The category of homogeneous objects in a family

Objects are tagged by `i`. Within a tag the original linear category is
unchanged, and between different tags the Hom space is zero. In particular,
the zero objects in different components keep their own tags. No sums
mixing the components are added here.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w u v

/-- The orthogonal union of the homogeneous categories `D i`. -/
structure OrthogonalSum {I : Type w} (D : I → Type u) where
  degree : I
  obj : D degree

namespace OrthogonalSum
variable {I : Type w} {D : I → Type u} [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]

/-- An arrow has a component for every identification of the two degrees.
This is a singleton when the degrees differ. -/
abbrev Hom (X Y : OrthogonalSum D) : Type v :=
  ∀ e : PLift (X.degree = Y.degree), X.obj ⟶ (e.down.symm ▸ Y.obj : D X.degree)

def compose : ∀ {X Y Z : OrthogonalSum D}, Hom X Y → Hom Y Z → Hom X Z
  | ⟨i,x⟩, ⟨j,y⟩, ⟨l,z⟩, f, g => fun e => by
    obtain ⟨e⟩ := e
    change i = l at e
    subst l
    by_cases h : i = j
    · subst j
      exact f ⟨rfl⟩ ≫ g ⟨rfl⟩
    · exact 0

theorem compose_eq {i : I} {x y z : D i}
    (f : Hom (D := D) ⟨i,x⟩ ⟨i,y⟩) (g : Hom (D := D) ⟨i,y⟩ ⟨i,z⟩) :
    compose f g ⟨rfl⟩ = f ⟨rfl⟩ ≫ g ⟨rfl⟩ := by simp [compose]

theorem compose_zero {i j : I} {x z : D i} {y : D j} (h : i ≠ j)
    (f : Hom (D := D) ⟨i,x⟩ ⟨j,y⟩) (g : Hom (D := D) ⟨j,y⟩ ⟨i,z⟩) :
    compose f g ⟨rfl⟩ = 0 := by simp [compose, h]

instance : Category.{v} (OrthogonalSum D) where
  Hom := Hom
  id X := fun _ => 𝟙 X.obj
  comp := compose
  id_comp := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f
    funext e
    obtain ⟨e⟩ := e
    change i = j at e
    subst j
    rw [compose_eq, Category.id_comp]
  comp_id := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f
    funext e
    obtain ⟨e⟩ := e
    change i = j at e
    subst j
    rw [compose_eq, Category.comp_id]
  assoc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ ⟨m,t⟩ f g h
    funext e
    obtain ⟨e⟩ := e
    change i = m at e
    subst m
    by_cases hj : i = j
    · subst j
      by_cases hl : i = l
      · subst l
        rw [compose_eq, compose_eq, compose_eq, compose_eq, Category.assoc]
      · rw [compose_zero hl, compose_eq, compose_zero hl, Limits.comp_zero]
    · rw [compose_zero hj f (compose g h)]
      by_cases hl : i = l
      · subst l
        rw [compose_eq, compose_zero hj, Limits.zero_comp]
      · exact compose_zero hl _ _

local instance homAdd (X Y : OrthogonalSum D) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Hom X Y))

instance : Preadditive (OrthogonalSum D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ f f' g
    funext e
    obtain ⟨e⟩ := e
    change i = l at e
    subst l
    change compose (f + f') g ⟨rfl⟩ = compose f g ⟨rfl⟩ + compose f' g ⟨rfl⟩
    by_cases hj : i = j
    · subst j
      rw [compose_eq, compose_eq, compose_eq]
      exact Preadditive.add_comp _ _ _ (f ⟨rfl⟩) (f' ⟨rfl⟩) (g ⟨rfl⟩)
    · rw [compose_zero hj, compose_zero hj, compose_zero hj, add_zero]
  comp_add := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ f g g'
    funext e
    obtain ⟨e⟩ := e
    change i = l at e
    subst l
    change compose f (g + g') ⟨rfl⟩ = compose f g ⟨rfl⟩ + compose f g' ⟨rfl⟩
    by_cases hj : i = j
    · subst j
      rw [compose_eq, compose_eq, compose_eq]
      exact Preadditive.comp_add _ _ _ (f ⟨rfl⟩) (g ⟨rfl⟩) (g' ⟨rfl⟩)
    · rw [compose_zero hj, compose_zero hj, compose_zero hj, add_zero]

/-- The only morphism between different degrees is zero. -/
theorem orthogonal {X Y : OrthogonalSum D} (f : X ⟶ Y) (h : X.degree ≠ Y.degree) :
    f = 0 := funext fun e => (h e.down).elim

/-- The canonical embedding `D i ⥤ ⊕ᵒ D`. -/
def inclusion (D : I → Type u) [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
    (i : I) : D i ⥤ OrthogonalSum D where
  obj x := ⟨i,x⟩
  map f _ := f
  map_id _ := rfl
  map_comp {x y z} f g := by
    funext e
    exact (compose_eq (D := D) (i := i) (x := x) (y := y) (z := z) (fun _ => f) (fun _ => g)).symm

/-- On a fixed component every arrow comes from a unique original arrow. -/
def fullyFaithful (D : I → Type u) [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
    (i : I) : (inclusion D i).FullyFaithful where
  preimage f := f ⟨rfl⟩
  map_preimage _ := by funext e; rfl
  preimage_map _ := by rfl

instance (i : I) : (inclusion D i).Full := (fullyFaithful D i).full
instance (i : I) : (inclusion D i).Faithful := (fullyFaithful D i).faithful
instance (i : I) : (inclusion D i).Additive where map_add := by intros; funext e; rfl

variable (k : Type*) [Semiring k] [∀ i, Linear k (D i)]

local instance homModule (X Y : OrthogonalSum D) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (Hom X Y))

instance : Linear k (OrthogonalSum D) where
  homModule X Y := homModule k X Y
  smul_comp := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ r f g
    funext e
    obtain ⟨e⟩ := e
    change i = l at e
    subst l
    change compose (r • f) g ⟨rfl⟩ = r • compose f g ⟨rfl⟩
    by_cases hj : i = j
    · subst j
      rw [compose_eq, compose_eq]
      exact Linear.smul_comp _ _ _ r (f ⟨rfl⟩) (g ⟨rfl⟩)
    · rw [compose_zero hj, compose_zero hj, smul_zero]
  comp_smul := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ f r g
    funext e
    obtain ⟨e⟩ := e
    change i = l at e
    subst l
    change compose f (r • g) ⟨rfl⟩ = r • compose f g ⟨rfl⟩
    by_cases hj : i = j
    · subst j
      rw [compose_eq, compose_eq]
      exact Linear.comp_smul _ _ _ (f ⟨rfl⟩) r (g ⟨rfl⟩)
    · rw [compose_zero hj, compose_zero hj, smul_zero]

instance (i : I) : (inclusion D i).Linear k where map_smul _ _ := by funext e; rfl

/-- The full subcategory with tag `i`. -/
abbrev fiber (D : I → Type u) [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)] (i : I) :
    ObjectProperty (OrthogonalSum D) := fun X => X.degree = i

/-- The fiber comparison keeps the object and all its maps. -/
def intoFiber (D : I → Type u) [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)] (i : I) :
    D i ⥤ (fiber D i).FullSubcategory where
  obj x := ⟨(inclusion D i).obj x,rfl⟩
  map f := ObjectProperty.homMk ((inclusion D i).map f)
  map_id x := (fiber D i).hom_ext ((inclusion D i).map_id x)
  map_comp f g := (fiber D i).hom_ext ((inclusion D i).map_comp f g)

instance (i : I) : (intoFiber D i).IsEquivalence where
  faithful := ⟨fun p => (inclusion D i).map_injective (congrArg (fun f => f.hom) p)⟩
  full := ⟨fun f => ⟨f.hom ⟨rfl⟩, (fiber D i).hom_ext (by funext e; rfl)⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨j,x⟩,h⟩
    change j = i at h
    subst j
    exact ⟨x,⟨Iso.refl _⟩⟩⟩

instance (i : I) : (intoFiber D i).Additive where map_add := by intros; rfl
instance (i : I) : (intoFiber D i).Linear k where map_smul _ _ := rfl

end OrthogonalSum
end CatLib
