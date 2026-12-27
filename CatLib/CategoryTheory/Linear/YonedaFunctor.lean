/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1462.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Linear.FunctorCategory

@[expose] public section

/-! # Linearity in the representing object of the linear Yoneda embedding

The two functorial actions on a linear bimodule are expressed using the standard
`Functor.Additive` and `Functor.Linear` instances. For the regular bimodule the
individual representable presheaves are already linear.
-/

namespace CategoryTheory

variable (k : Type*) [CommRing k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]

instance linearYoneda_additive : (linearYoneda k C).Additive where
  map_add {X Y f g} := by
    ext X h
    exact Preadditive.comp_add _ _ _ h f g

instance linearYoneda_linear : (linearYoneda k C).Linear k where
  map_smul f r := by
    ext X h
    exact Linear.comp_smul _ _ _ h r f

end CategoryTheory
