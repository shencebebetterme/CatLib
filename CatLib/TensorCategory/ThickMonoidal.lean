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

namespace CatLib.TensorCategory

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

section Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]

/-- The retracts of the values of an additive monoidal functor, on a category with direct
sums of two objects, form a thick monoidal class. -/
theorem isThickMonoidal_retract_obj [HasBinaryBiproducts C] (F : C ⥤ D) [F.Additive]
    [F.Monoidal] :
    IsThickMonoidal (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) where
  prop_unit := ⟨𝟙_ C, ⟨(Functor.Monoidal.εIso F).retract⟩⟩
  prop_tensor := by
    rintro Y₁ Y₂ ⟨X₁, ⟨r₁⟩⟩ ⟨X₂, ⟨r₂⟩⟩
    exact ⟨X₁ ⊗ X₂, ⟨{ i := (r₁.i ⊗ₘ r₂.i) ≫ Functor.LaxMonoidal.μ F X₁ X₂
                       r := Functor.OplaxMonoidal.δ F X₁ X₂ ≫ (r₁.r ⊗ₘ r₂.r)
                       retract := by
                        rw [Category.assoc, Functor.Monoidal.μ_δ_assoc,
                          tensorHom_comp_tensorHom, r₁.retract, r₂.retract,
                          id_tensorHom_id] }⟩⟩
  of_retract := by
    rintro Y' Y r ⟨X, ⟨r'⟩⟩
    exact ⟨X, ⟨r.trans r'⟩⟩
  prop_biprod := by
    rintro Y₁ Y₂ b hb ⟨X₁, ⟨r₁⟩⟩ ⟨X₂, ⟨r₂⟩⟩
    refine ⟨X₁ ⊞ X₂, ⟨{ i := b.fst ≫ r₁.i ≫ F.map biprod.inl + b.snd ≫ r₂.i ≫ F.map biprod.inr
                        r := F.map biprod.fst ≫ r₁.r ≫ b.inl + F.map biprod.snd ≫ r₂.r ≫ b.inr
                        retract := ?_ }⟩⟩
    have h11 : F.map (biprod.inl : X₁ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.fst = 𝟙 _ := by
      rw [← F.map_comp, biprod.inl_fst, F.map_id]
    have h12 : F.map (biprod.inl : X₁ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.snd = 0 := by
      rw [← F.map_comp, biprod.inl_snd, F.map_zero]
    have h21 : F.map (biprod.inr : X₂ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.fst = 0 := by
      rw [← F.map_comp, biprod.inr_fst, F.map_zero]
    have h22 : F.map (biprod.inr : X₂ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.snd = 𝟙 _ := by
      rw [← F.map_comp, biprod.inr_snd, F.map_id]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    rw [reassoc_of% h11, reassoc_of% h12, reassoc_of% h21, reassoc_of% h22]
    simp only [zero_comp, comp_zero, add_zero, zero_add, r₁.retract_assoc, r₂.retract_assoc]
    exact IsBilimit.binary_total hb

end Functor

end CatLib.TensorCategory
