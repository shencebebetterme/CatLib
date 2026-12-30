/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:31:15 +08:00
-/
module

public import CatLib.CategoryTheory.ChosenPreimages
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Structure on equivalences with prescribed object preimages

The forward functor is unchanged, so it preserves its additive, linear
and monoidal structures.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
variable {H K : Type*} [Category* H] [Category* K]
  (J : H ⥤ K) (ff : J.FullyFaithful) (X : K → H) (iso : ∀ Y, J.obj (X Y) ≅ Y)

instance [Preadditive H] [Preadditive K] [J.Additive] :
    (equivalenceOfLifts J ff X iso).functor.Additive := inferInstanceAs J.Additive

instance {k : Type*} [Semiring k] [Preadditive H] [Preadditive K]
    [Linear k H] [Linear k K] [J.Linear k] :
    (equivalenceOfLifts J ff X iso).functor.Linear k := inferInstanceAs (J.Linear k)

instance [MonoidalCategory H] [MonoidalCategory K] [J.Monoidal] :
    (equivalenceOfLifts J ff X iso).functor.Monoidal := inferInstanceAs J.Monoidal

end CatLib
