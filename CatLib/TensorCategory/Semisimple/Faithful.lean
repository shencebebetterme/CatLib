/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:46:02 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence

/-! # Faithful tensor functors reflect the fusion condition -/

public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable {k C D : Type*} [Field k] [Category* C] [Category* D]

/-- A faithful linear tensor functor reflects the scalar condition on the unit. -/
theorem unit_scalars_of_faithful [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Linear k] [F.Monoidal] [F.Faithful]
    (h : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  bijective_algebraMap_end_of_faithful F _
    (bijective_algebraMap_end_of_iso (Functor.Monoidal.εIso F) h)

/-- A linear tensor equivalence pulls scalar unit endomorphisms back from
any tensor category, without semisimplicity on the target. -/
theorem unit_scalars_of_equivalence (k : Type*) [Field k]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [Abelian D] [Linear k D] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D]
    [IsTensorCategory k D] (e : C ≌ D) [e.functor.Linear k] [e.functor.Monoidal] :
    Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  unit_scalars_of_faithful e.functor (IsTensorCategory.unit_scalars (k := k) (C := D))

/-- A multifusion category admitting a faithful linear tensor functor to
a category with scalar unit endomorphisms is fusion. -/
theorem isFusion_of_faithful [MultifusionCategory k C]
    [Preadditive D] [Linear k D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Linear k] [F.Monoidal] [F.Faithful]
    (h : Function.Bijective (algebraMap k (End (𝟙_ D)))) : IsFusionCategory k C :=
  { (inferInstance : IsMultifusionCategory k C) with
    unit_scalars := unit_scalars_of_faithful F h }

end CatLib
