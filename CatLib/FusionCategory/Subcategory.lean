/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Fusion subcategories of a fusion category, as properties of objects.
-/
public import CatLib.TensorCategory.Existence
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Retract

@[expose] public section
open CatLib
/-! # Fusion subcategories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- A fusion subcategory of a fusion category `C` over the field `k`, given by the property
`P` of its objects. The full subcategory on `P` is a tensor subcategory: `P` holds of the unit
object, and of `X ⊗ Y` and of every direct sum of `X` and `Y` whenever it holds of `X` and of
`Y`. Moreover every direct summand of an object with `P` has `P`, in the form that every
retract of such an object has `P`.

Convention: a direct summand is read as a retract (the same when idempotents split); a tensor subcategory has the unit object, tensor products and direct sums of two objects (points of bilimit binary bicones); closure under duals is not a condition but a theorem of the source (Corollary F.7).

See more: dgno-braided-fusion-i p.7 -/
class IsFusionSubcategory (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [AdmitsFusion k C] (P : ObjectProperty C) : Prop
    extends P.IsMonoidal, P.IsStableUnderRetracts where
  prop_biprod : ∀ {X Y : C} (b : BinaryBicone X Y), b.IsBilimit → P X → P Y → P b.pt

end CatLib.TensorCategory
