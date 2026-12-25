/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:16:43 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Monoidal
public import CatLib.CategoryTheory.Linear.ModuleObjects.QuotientColimit
public import CatLib.CategoryTheory.Linear.ModuleObjects.Colimit


/-! # The balancing relations as natural transformations
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

variable (X : ModuleObjects k K C)

abbrev rawLeft := forget k K C ⋙ tensorLeft X.obj
abbrev rawRight := forget k K C ⋙ tensorRight X.obj

def leftProjection : rawLeft X ⟶ tensorLeft X ⋙ forget k K C where
  app := q X
  naturality _ _ f := (q_whiskerLeft X f).symm

def rightProjection : rawRight X ⟶ tensorRight X ⋙ forget k K C where
  app M := q M X
  naturality _ _ f := (q_whiskerRight X f).symm

instance (M : ModuleObjects k K C) : Epi ((leftProjection X).app M) :=
  inferInstanceAs (Epi (q X M))
instance (M : ModuleObjects k K C) : Epi ((rightProjection X).app M) :=
  inferInstanceAs (Epi (q M X))

def leftFirst (a : K) : rawLeft X ⟶ rawLeft X where
  app M := (X.ρ a).asHom ▷ M.obj
  naturality _ _ f := whisker_exchange _ (hom f)

def leftLast (a : K) : rawLeft X ⟶ rawLeft X where
  app M := X.obj ◁ (M.ρ a).asHom
  naturality M N f := by
    change X.obj ◁ hom f ≫ X.obj ◁ (N.ρ a).asHom = X.obj ◁ (M.ρ a).asHom ≫ X.obj ◁ hom f
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, comm]

def rightFirst (a : K) : rawRight X ⟶ rawRight X where
  app M := (M.ρ a).asHom ▷ X.obj
  naturality M N f := by
    change hom f ▷ X.obj ≫ (N.ρ a).asHom ▷ X.obj = (M.ρ a).asHom ▷ X.obj ≫ hom f ▷ X.obj
    rw [← comp_whiskerRight, ← comp_whiskerRight, comm]

def rightLast (a : K) : rawRight X ⟶ rawRight X where
  app M := M.obj ◁ (X.ρ a).asHom
  naturality _ _ f := (whisker_exchange (hom f) _).symm

variable {J : Type*} [Category* J] (H : J ⥤ ModuleObjects k K C)

theorem left_preserves [PreservesColimit H (rawLeft X)] : PreservesColimit H (tensorLeft X) := by
  have : PreservesColimit H (tensorLeft X ⋙ forget k K C) :=
    quotient_preserves (leftProjection X) (leftFirst X) (leftLast X) H
      (fun a M => balance X M a)
      (fun {M _} f h => ⟨desc (M := X) (N := M) f h, q_desc (M := X) (N := M) f h⟩)
  exact preservesColimit_of_reflects_of_preserves _ (forget k K C)

theorem right_preserves [PreservesColimit H (rawRight X)] :
    PreservesColimit H (tensorRight X) := by
  have : PreservesColimit H (tensorRight X ⋙ forget k K C) :=
    quotient_preserves (rightProjection X) (rightFirst X) (rightLast X) H
      (fun a M => balance M X a)
      (fun {M _} f h => ⟨desc (M := M) (N := X) f h, q_desc (M := M) (N := X) f h⟩)
  exact preservesColimit_of_reflects_of_preserves _ (forget k K C)

end CatLib.ModuleObjects.Balanced
