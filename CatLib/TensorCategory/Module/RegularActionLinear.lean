/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:55:02 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! # The regular action inherits the properties of left tensoring

For the action of `C` on itself, `actionLeft C A` is `tensorLeft A`.
Use this identification before passing to modules over an algebra.
-/

public section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C}

instance regularActionAdditive [Preadditive C] [MonoidalPreadditive C] :
    (actionLeft C A).Additive := inferInstanceAs (tensorLeft A).Additive

instance regularActionLinear (k : Type*) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] :
    (actionLeft C A).Linear k := inferInstanceAs ((tensorLeft A).Linear k)

instance regularActionRightExact [PreservesFiniteColimits (tensorLeft A)] :
    PreservesFiniteColimits (actionLeft C A) :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft A))

end CatLib.LeftActionModules
