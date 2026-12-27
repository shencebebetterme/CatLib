/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Multifusion 2-categories with the projections to the simple summands of their units, and the
contexts of these summands.
-/
public import CatLib.TwoCategory.Classification.BimoduleContexts
public import CatLib.TwoCategory.Classification.Contexts
public import CatLib.TwoCategory.Classification.Corners.CornerMap
public import CatLib.TwoCategory.Classification.Corners.Duals
public import CatLib.TwoCategory.Classification.Corners.MugerCentre
public import CatLib.TwoCategory.Classification.Corners.Nonzero
public import CatLib.TwoCategory.WittStrings

@[expose] public section
/-!
# Contexts of the simple summands of the unit

The simple summands of the unit of a multifusion 2-category with centre `sVect` are the objects of a
Morita context: its 2-categories of morphisms are the corners.

## Main definitions

* `CatLib.HigherCategory.MultifusionClassification.SplitMultifusion`: the category of multifusion
  2-categories with centre `sVect` and the projections to `n + 1` simple summands of their units.
* `CatLib.HigherCategory.MultifusionClassification.SplitMultifusion.context`: the context of the summands.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.Framed.IsSplit.isInvertible`: the corners are a
  context.
-/

universe u

open CategoryTheory CatLib.TwoCategory CatLib.TensorCategory
open CatLib.HigherCategory.MultifusionClassification (InvertibleContext)

namespace CatLib.HigherCategory.MultifusionClassification

/-- **The corners of a multifusion 2-category with centre `sVect` are a Morita context.** -/
theorem Framed.IsSplit.isInvertible {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {X : Framed.{u, u} k (Fin (n + 1)) (VecG.superVec k)} (hX : X.IsSplit) :
    InvertibleContext k (Framed.corners.obj X) where
  isFiniteSemisimple := isFiniteSemisimple_corner _ _ hX.idempotent
    hX.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
  hasAdjoints := hasAdjoints_corner _ _ hX.isMultifusion.isFiniteSemisimpleTwoCategory.adjoints.both
  hasDuals := hasDuals_corner _ _ hX.isMultifusion.hasDuals
  isFusion := hX.isFusion
  mugerCenter_eq := hX.mugerCenter_eq
  detectedByUnit := hX.detectedByUnit
  exists_not_isZero := hX.exists_not_isZero

variable (k : Type u) [Field k]

/-- Multifusion 2-categories with centre `sVect` and the projections to the simple summands of their
units. -/
@[ext]
structure SplitMultifusion (n : ℕ) where
  /-- The linear Gray monoid with its central functor and the projections. -/
  toFramed : Framed.{u, u} k (Fin (n + 1)) (VecG.superVec k)
  /-- It is multifusion, and these are the projections. -/
  isSplit : toFramed.IsSplit

namespace SplitMultifusion

variable {k} {n : ℕ}

/-- The morphisms are the weak equivalences. -/
instance : Category (SplitMultifusion k n) where
  Hom X Y := {Φ : X.toFramed ⟶ Y.toFramed //
    LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor}
  id X := ⟨𝟙 X.toFramed, LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  comp Φ Ψ := ⟨Φ.1 ≫ Ψ.1, Φ.2.comp Ψ.2⟩
  id_comp Φ := Subtype.ext (Category.id_comp Φ.1)
  comp_id Φ := Subtype.ext (Category.comp_id Φ.1)
  assoc Φ Ψ Θ := Subtype.ext (Category.assoc Φ.1 Ψ.1 Θ.1)

/-- The context of the simple summands of the unit. -/
def context [IsAlgClosed k] [CharZero k] : SplitMultifusion k n ⥤ BimoduleContext k n where
  obj X := ⟨Framed.corners.obj X.toFramed, X.isSplit.isInvertible⟩
  map {X Y} Φ := ⟨Framed.corners.map Φ.1, Y.isSplit.isInvertible.isWeakEquivalence _
    (fun i j x y => Framed.isEquivalence_corners_map Φ.1 i j x y (Φ.2.isEquivalence _ _ _ _))
    X.isSplit.isInvertible.exists_not_isZero⟩
  map_id _ := Subtype.ext (Framed.corners.map_id _)
  map_comp _ _ := Subtype.ext (Framed.corners.map_comp _ _)

end SplitMultifusion

end CatLib.HigherCategory.MultifusionClassification
