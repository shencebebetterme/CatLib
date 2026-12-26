/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.CStar.Inner.
-/
module
public import CatLib.FusionCategory.Unitarity.CStar.Defs.Properties
public import CatLib.FusionCategory.Unitarity.CStar.Inner
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.SimpleClass.Properties

@[expose] public section
open CatLib
/-! # C*-categories: the Hermitian form on the morphisms out of a simple object -/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace CatLib.TensorCategory

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [AdmitsLocallyFinite ℂ D]
  [DaggerCategory D] [DaggerLinear D] [PositiveDagger D]

end CatLib.TensorCategory
