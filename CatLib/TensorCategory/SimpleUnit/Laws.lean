/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A semisimple object whose endomorphisms are the scalars is simple; the unit object of a
fusion category is simple.
-/
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.SemisimpleDirectSum

@[expose] public section
open CatLib
/-!
# The unit object of a fusion category is simple

* `CatLib.HasSimpleBiproduct.simple_of_bijective`: a semisimple object `X` of a
  `k`-linear category for which `k → End X` is bijective is simple.
* `CatLib.AdmitsTensor.simple_unit`: the unit object of a fusion category is simple.
-/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A semisimple object whose endomorphisms are exactly the scalars is simple: among the
finitely many simple summands there is one (else the identity is zero) and only one (else two of
the projections onto summands are non-zero scalars with product zero). -/
theorem _root_.CatLib.HasSimpleBiproduct.simple_of_bijective {X : C} (h : HasSimpleBiproduct X)
    (hb : Function.Bijective (algebraMap k (End X))) : Simple X :=
  simple_of_exists_bicone_simple_of_bijective k h hb

end CatLib.TensorCategory
