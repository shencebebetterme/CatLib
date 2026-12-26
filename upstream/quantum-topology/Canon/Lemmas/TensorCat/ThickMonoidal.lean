/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # Thick monoidal classes of objects and fusion subcategories: first properties -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v v' u u'

section ZeroMorphisms

/-- A class `P` of objects of a monoidal category with zero morphisms is thick monoidal when
it contains the unit object and is closed under tensor products, under direct sums of two
objects (the point of a binary bicone that is a bilimit) and under retracts. In a fusion
category these are the fusion subcategories. -/
class IsThickMonoidal {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    (P : ObjectProperty C) : Prop
    extends P.IsMonoidal, P.IsStableUnderRetracts where
  prop_biprod : ∀ {X Y : C} (b : BinaryBicone X Y), b.IsBilimit → P X → P Y → P b.pt

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

namespace IsThickMonoidal

variable (P : ObjectProperty C) [IsThickMonoidal P]

/-- A thick monoidal class contains every object isomorphic to one of its objects. -/
theorem prop_of_iso {X Y : C} (e : X ≅ Y) (hX : P X) : P Y :=
  P.prop_of_retract e.symm.retract hX

/-- A thick monoidal class contains every zero object: a zero object is a retract of the
unit object. -/
theorem prop_of_isZero {X : C} (hX : IsZero X) : P X :=
  P.prop_of_retract (hX.retract (𝟙_ C)) P.prop_unit

end IsThickMonoidal

end ZeroMorphisms

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

namespace IsThickMonoidal

variable (P : ObjectProperty C) [IsThickMonoidal P]

/-- In a preadditive category a thick monoidal class contains every product of two of its
objects, because such a product is a direct sum. -/
theorem prop_of_isLimit_binaryFan {X Y : C} {t : Cone (pair X Y)} (ht : IsLimit t) (hX : P X)
    (hY : P Y) : P t.pt :=
  prop_biprod (BinaryBicone.ofLimitCone ht) (binaryBiconeIsBilimitOfLimitConeOfIsLimit ht) hX hY

/-- In a preadditive category a thick monoidal class is closed under binary products, in the
sense of Mathlib's class. -/
instance isClosedUnderBinaryProducts : P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have ht : IsLimit ((Cone.postcompose (diagramIsoPair h.diag).hom).obj (Cone.mk X h.π)) :=
      (IsLimit.postcomposeHomEquiv (diagramIsoPair h.diag) _).symm h.isLimit
    exact prop_of_isLimit_binaryFan P ht (h.prop_diag_obj _) (h.prop_diag_obj _)

/-- In a preadditive category a thick monoidal class contains every terminal object, since
such an object is a zero object. -/
theorem prop_of_isTerminal {X : C} (hX : IsTerminal X) : P X :=
  prop_of_isZero P ((IsZero.iff_id_eq_zero X).2 (hX.hom_ext _ _))

/-- In a preadditive category a thick monoidal class is closed under empty products, in the
sense of Mathlib's class. -/
instance isClosedUnderLimitsOfShape_empty :
    P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact prop_of_isTerminal P ((IsLimit.equivOfNatIsoOfIso p.diag.uniqueFromEmpty _ _
      (by exact Cone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩))).1 p.isLimit)

/-- A thick monoidal class of a preadditive category with finite products is closed under
finite products, in the sense of Mathlib's class. -/
instance isClosedUnderFiniteProducts [HasFiniteProducts C] : P.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- A thick monoidal class of a preadditive category with finite products contains every
direct sum of finitely many of its objects. -/
theorem prop_of_bicone [HasFiniteProducts C] {J : Type*} [Finite J] {f : J → C}
    (b : Bicone f) (hb : b.IsBilimit) (h : ∀ j, P (f j)) : P b.pt :=
  P.prop_of_isLimit_fan hb.isLimit h

end IsThickMonoidal

end Preadditive

end TensorCat
