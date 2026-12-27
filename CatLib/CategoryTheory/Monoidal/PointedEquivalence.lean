/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:19:42 +08:00
-/
module
/-
Adapted from CatLib.FusionCategory.Finiteness.PointedDual.
Copyright (c) 2026 Ce Shen.
-/

public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Pointedness under monoidal equivalence -/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.Limits

/-- Pointedness is invariant under any monoidal equivalence. -/
theorem pointed_iff_of_monoidal_equivalence
    {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B] [MonoidalCategory D]
    [HasZeroMorphisms B] [HasZeroMorphisms D] (E : B ≌ D) [E.functor.Monoidal] :
    IsPointedTensorCategory (C := B) ↔ IsPointedTensorCategory (C := D) := by
  let := E.inverseMonoidal
  constructor
  · intro p X _
    exact ((p _ (simple_obj E.inverse X)).map E.functor).of_iso (E.counitIso.app X)
  · intro p X _
    exact ((p _ (simple_obj E.functor X)).map E.inverse).of_iso (E.unitIso.symm.app X)

end CatLib
