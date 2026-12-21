/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:19:19 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Dagger categories and complex C*-categories

Adjoints reverse arrows and fix objects. In a C*-category each morphism space
has a complete complex norm, and the positive endomorphism `f ≫ dagger f` is
of the form `a ≫ dagger a` for an endomorphism of the source of `f`.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace CatLib

universe v u

/-- An identity-on-objects contravariant involution on a fixed category. -/
class DaggerCategory (C : Type u) [Category.{v} C] where
  dagger {X Y : C} : (X ⟶ Y) → (Y ⟶ X)
  dagger_id (X : C) : dagger (𝟙 X) = 𝟙 X
  dagger_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger {X Y : C} (f : X ⟶ Y) : dagger (dagger f) = f

export DaggerCategory (dagger)
attribute [simp] DaggerCategory.dagger_id DaggerCategory.dagger_comp DaggerCategory.dagger_dagger

/-- A unitary isomorphism has its inverse as adjoint. -/
def IsUnitaryIso {C : Type u} [Category.{v} C] [DaggerCategory C] {X Y : C} (e : X ≅ Y) : Prop :=
  dagger e.hom = e.inv

theorem IsUnitaryIso.symm {C : Type u} [Category.{v} C] [DaggerCategory C] {X Y : C}
    {e : X ≅ Y} (h : IsUnitaryIso e) : IsUnitaryIso e.symm := by
  change dagger e.inv = e.hom
  rw [← h, DaggerCategory.dagger_dagger]

/-- A complex C*-category on the given category and complex-linear structure.
The Banach norms use the existing addition and scalar action on each Hom.
Positivity is expressed in the endomorphism algebra of the source. -/
class CStarCategory (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    extends DaggerCategory C where
  dagger_add {X Y : C} (f g : X ⟶ Y) : dagger (f + g) = dagger f + dagger g
  dagger_smul {X Y : C} (z : ℂ) (f : X ⟶ Y) : dagger (z • f) = star z • dagger f
  homNorm (X Y : C) : Norm (X ⟶ Y)
  normCore (X Y : C) : letI := homNorm X Y; NormedSpace.Core ℂ (X ⟶ Y)
  complete (X Y : C) : letI := homNorm X Y
                       letI := NormedAddCommGroup.ofCore (normCore X Y)
                       CompleteSpace (X ⟶ Y)
  norm_comp_le {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (homNorm X Z).norm (f ≫ g) ≤ (homNorm X Y).norm f * (homNorm Y Z).norm g
  norm_comp_dagger {X Y : C} (f : X ⟶ Y) :
    (homNorm X X).norm (f ≫ dagger f) = (homNorm X Y).norm f ^ 2
  comp_dagger_positive {X Y : C} (f : X ⟶ Y) :
    ∃ a : X ⟶ X, f ≫ dagger f = a ≫ dagger a

attribute [simp] CStarCategory.dagger_add CStarCategory.dagger_smul

namespace CStarCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [CStarCategory C]

/-- The Banach norm on a Hom space of a C*-category. -/
abbrev norm {X Y : C} (f : X ⟶ Y) : ℝ := (homNorm X Y).norm f

/-- Use this normed additive group locally for analysis on a Hom space. -/
abbrev homNormedAddCommGroup (X Y : C) : NormedAddCommGroup (X ⟶ Y) :=
  letI := homNorm X Y
  NormedAddCommGroup.ofCore (normCore X Y)

/-- The complex normed space of morphisms, with the categorical addition and scalar action. -/
abbrev homNormedSpace (X Y : C) : letI := homNormedAddCommGroup X Y
                                  NormedSpace ℂ (X ⟶ Y) :=
  letI := homNorm X Y
  letI := homNormedAddCommGroup X Y
  NormedSpace.ofCore (normCore X Y)

end CStarCategory

namespace Unitary

/-- The underlying functor respects the specified adjoints. -/
def PreservesDagger {A B : Type*} [Category* A] [Category* B] [DaggerCategory A] [DaggerCategory B]
    (F : A ⥤ B) : Prop :=
  ∀ {X Y : A} (f : X ⟶ Y), F.map (dagger f) = dagger (F.map f)

end Unitary

end CatLib
