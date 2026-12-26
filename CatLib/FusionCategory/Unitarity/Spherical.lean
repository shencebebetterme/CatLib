/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Dagger.Positive
public import CatLib.TensorCategory.Unitary.Coherence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
/-!
# Unitary monoidal and braided categories

A unitary structure on a `ℂ`-linear monoidal category is an antilinear involutive dagger which is
positive, compatible with the tensor product, and makes the coherence isomorphisms unitary; on a
braided category it moreover makes the braiding unitary.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

namespace CatLib.FusionCategory

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- A choice of a proper, conjugate-linear, monoidal dagger. This bundles
the data when the choice of dagger itself varies, for example when correcting
its signs. It does not assert that every square is a positive square. -/
structure MonoidalUnitaryStructure extends DaggerCategory C, DaggerLinear C, IsProperDagger C,
    UnitaryMonoidalCategory C

/-- A unitary structure on a `ℂ`-linear braided monoidal category: a unitary structure on the
monoidal category which also sends braidings to their inverses.

-/
structure UnitaryStructure [BraidedCategory C] extends MonoidalUnitaryStructure C where
  /-- Braidings are unitary. -/
  dagger_braiding : ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv

/-- A braided `ℂ`-linear category is unitary if it admits a unitary structure.

-/
def IsUnitary [BraidedCategory C] : Prop :=
  Nonempty (UnitaryStructure C)

end CatLib.FusionCategory
