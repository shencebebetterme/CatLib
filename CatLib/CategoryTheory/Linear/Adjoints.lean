/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Linearity of adjoint functors

The two proofs use only naturality of the unit or counit. In particular,
they work for preadditive categories over a semiring and for unrelated
hom universes.
-/

@[expose] public section

namespace CatLib
open CategoryTheory

variable (k : Type*) [Semiring k] {A B : Type*} [Category* A] [Preadditive A] [Linear k A]
  [Category* B] [Preadditive B] [Linear k B] {F : A ⥤ B} {G : B ⥤ A}

/-- A right adjoint of a linear functor is linear. -/
theorem linear_of_left_adjoint (adj : F ⊣ G) [F.Linear k] : G.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_counit, adj.homEquiv_counit, F.map_smul, Linear.smul_comp,
      adj.counit_naturality, adj.counit_naturality, Linear.comp_smul]

/-- A left adjoint of a linear functor is linear. -/
theorem linear_of_right_adjoint (adj : F ⊣ G) [G.Linear k] : F.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, G.map_smul, Linear.comp_smul,
      adj.unit_naturality, adj.unit_naturality, Linear.smul_comp]

end CatLib
