/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:38:30 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Iso
public import Mathlib.CategoryTheory.Products.Basic

/-! # Componentwise adjoints on products -/

@[expose] public section
namespace CatLib
open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [DaggerCategory C] [DaggerCategory D]

instance DaggerCategory.prod : DaggerCategory (C × D) where
  dagger f := (dagger f.1,dagger f.2)
  dagger_id X := Prod.ext (DaggerCategory.dagger_id X.1) (DaggerCategory.dagger_id X.2)
  dagger_comp f g := Prod.ext (DaggerCategory.dagger_comp f.1 g.1)
    (DaggerCategory.dagger_comp f.2 g.2)
  dagger_dagger f := Prod.ext (DaggerCategory.dagger_dagger f.1)
    (DaggerCategory.dagger_dagger f.2)

theorem IsUnitaryIso.prod {X X' : C} {Y Y' : D} {a : X ≅ X'} {b : Y ≅ Y'}
    (h : IsUnitaryIso a) (k : IsUnitaryIso b) : IsUnitaryIso (a.prod b) :=
  Prod.ext h k

end CatLib
