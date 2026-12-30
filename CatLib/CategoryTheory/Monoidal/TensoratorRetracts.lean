/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:41:03 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-! # Invertibility of tensor comparisons on generators -/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Test a morphism from `P ⊗ T` on generators for `P`.  The first hypothesis
identifies the tensor product with the one on the free object.  After this
identification it suffices to test the composite on underlying objects. -/
theorem isIso_of_tensor_generators (U : D ⥤ C) [U.LaxMonoidal] [U.ReflectsIsomorphisms]
    {P T Q M : D} {X : C} (f : P ⊗ T ⟶ Q) (g : M ≅ P) (u : X ⟶ U.obj M)
    (free : IsIso (u ▷ U.obj T ≫ μ U M T))
    (comp : IsIso ((u ≫ U.map g.hom) ▷ U.obj T ≫ μ U P T ≫ U.map f)) : IsIso f := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← Category.assoc] at comp
  have := IsIso.of_isIso_comp_left (u ▷ U.obj T ≫ μ U M T) (U.map (g.hom ▷ T) ≫ U.map f)
  have := IsIso.of_isIso_comp_left (U.map (g.hom ▷ T)) (U.map f)
  exact isIso_of_reflects_iso f U

/-- The tensorator of a lax monoidal functor as a transformation in its
first variable. -/
def tensoratorRight (H : C ⥤ D) [H.LaxMonoidal] (Y : C) :
    H ⋙ tensorRight (H.obj Y) ⟶ tensorRight Y ⋙ H where
  app X := μ H X Y
  naturality _ _ f := μ_natural_left H f Y

theorem isIso_tensorator_of_retract (H : C ⥤ D) [H.LaxMonoidal]
    {X X' : C} (r : Retract X X') (Y : C) (h : IsIso (μ H X' Y)) :
    IsIso (μ H X Y) :=
  MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _)
    ((tensoratorRight H Y).retractArrowApp r) h

/-- Invertibility of the tensorator in the first argument can be checked
on any collection of objects generating the source under retracts. -/
@[instance_reducible] def monoidalOfRetracts (H : C ⥤ D) [H.LaxMonoidal] [IsIso (ε H)]
    {ι : Type*} (family : ι → C) (dense : ∀ X, ∃ i, Nonempty (Retract X (family i)))
    (test : ∀ i Y, IsIso (μ H (family i) Y)) : H.Monoidal := by
  letI (X Y : C) : IsIso (μ H X Y) := by
    obtain ⟨i, ⟨r⟩⟩ := dense X
    exact isIso_tensorator_of_retract H r Y (test i Y)
  exact Functor.Monoidal.ofLaxMonoidal _

end CatLib
