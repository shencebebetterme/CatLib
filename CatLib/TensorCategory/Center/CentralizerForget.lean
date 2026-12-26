/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The forgetful functor of a Drinfeld centre is full on the centralizer of the image of a functor
whose underlying objects generate the category under retracts.
-/
public import CatLib.TensorCategory.CentralizerCharge

@[expose] public section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CatLib.FusionCenter.centerRigid
/-!
# The centralizer of a dominant central functor

Let `α : A ⥤ Center F` be a functor to the Drinfeld centre of a monoidal category `F`
such that every object of `F` is a retract of the underlying object of some `α X`, and let
`K'` be the centralizer of the essential image of `α`.  The half-braiding of an object of `K'`
at the underlying object of `α X` is the inverse of the half-braiding of `α X` at it
(`CatLib.TensorCategory.Center.centralizer_essImage_iff`), so it is determined by the underlying
object, and, half-braidings being natural, so is its half-braiding at every retract.  Hence:

* `CatLib.TensorCategory.Center.whiskerRight_comp_halfBraiding_of_centralizer_essImage`: every
  morphism of `F` between the underlying objects of two objects of `K'` commutes with their
  half-braidings;
* `CatLib.TensorCategory.Center.exists_map_eq_of_centralizer_essImage`,
  `CatLib.TensorCategory.Center.exists_iso_of_centralizer_essImage`: it is the underlying morphism
  of a morphism of the centre, an isomorphism if it is one: the forgetful functor from `K'` to
  `F` is full.

This is the form, without modules, of the statement that the local modules of a commutative
algebra are a full subcategory of its modules.
-/

universe v v₁ u u₁

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

open CategoryTheory MonoidalCategory

variable {F : Type u} [Category.{v} F] [MonoidalCategory F] {A : Type u₁} [Category.{v₁} A]
  (α : A ⥤ Center F)

/-- Let every object of `F` be a retract of the underlying object of some `α X`.  A morphism of
`F` between the underlying objects of two objects of the Drinfeld centre that centralize the
image of `α` commutes with their half-braidings. -/
theorem whiskerRight_comp_halfBraiding_of_centralizer_essImage
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((α.obj X).1)))
    {Y Y' : Center F} (hY : braidedCentralizer α.essImage Y) (hY' : braidedCentralizer α.essImage Y')
    (g : Y.1 ⟶ Y'.1) (U : F) :
    g ▷ U ≫ (Y'.2.β U).hom = (Y.2.β U).hom ≫ U ◁ g := by
  obtain ⟨X, ⟨r⟩⟩ := hdom U
  -- at the underlying object of `α X`
  have h₀ : g ▷ (α.obj X).1 ≫ (Y'.2.β ((α.obj X).1)).hom =
      (Y.2.β ((α.obj X).1)).hom ≫ (α.obj X).1 ◁ g := by
    have h := (centralizer_essImage_iff α Y).1 hY X
    have h' := (centralizer_essImage_iff α Y').1 hY' X
    change (Y.2.β (α.obj X).1).hom = ((α.obj X).2.β Y.1).inv at h
    change (Y'.2.β (α.obj X).1).hom = ((α.obj X).2.β Y'.1).inv at h'
    rw [h, h',
      Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact ((α.obj X).2.naturality g).symm
  -- at a retract
  calc g ▷ U ≫ (Y'.2.β U).hom
      = g ▷ U ≫ Y'.1 ◁ r.i ≫ Y'.1 ◁ r.r ≫ (Y'.2.β U).hom := by
        rw [← whiskerLeft_comp_assoc, r.retract, whiskerLeft_id, Category.id_comp]
    _ = Y.1 ◁ r.i ≫ (g ▷ (α.obj X).1 ≫
          (Y'.2.β ((α.obj X).1)).hom) ≫ r.r ▷ Y'.1 := by
        rw [Y'.2.naturality r.r, ← whisker_exchange_assoc, Category.assoc]
    _ = Y.1 ◁ r.i ≫ (Y.2.β ((α.obj X).1)).hom ≫
          r.r ▷ Y.1 ≫ U ◁ g := by
        rw [h₀, Category.assoc, whisker_exchange]
    _ = (Y.2.β U).hom ≫ U ◁ g := by
        rw [← Y.2.naturality_assoc r.r, ← whiskerLeft_comp_assoc, r.retract,
          whiskerLeft_id, Category.id_comp]

/-- Let every object of `F` be a retract of the underlying object of some `α X`.  A morphism of
`F` between the underlying objects of two objects of the Drinfeld centre that centralize the
image of `α` is the underlying morphism of a morphism of the centre. -/
theorem exists_map_eq_of_centralizer_essImage
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((α.obj X).1)))
    {Y Y' : Center F} (hY : braidedCentralizer α.essImage Y) (hY' : braidedCentralizer α.essImage Y')
    (g : Y.1 ⟶ Y'.1) : ∃ φ : Y ⟶ Y', (Center.forget F).map φ = g :=
  ⟨Center.Hom.mk g (whiskerRight_comp_halfBraiding_of_centralizer_essImage α hdom hY hY' g), rfl⟩

/-- Let every object of `F` be a retract of the underlying object of some `α X`.  An
isomorphism of `F` between the underlying objects of two objects of the Drinfeld centre that
centralize the image of `α` is the underlying morphism of an isomorphism of the centre. -/
theorem exists_iso_of_centralizer_essImage
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((α.obj X).1)))
    {Y Y' : Center F} (hY : braidedCentralizer α.essImage Y) (hY' : braidedCentralizer α.essImage Y')
    (i : Y.1 ≅ Y'.1) : ∃ φ : Y ≅ Y', (Center.forget F).map φ.hom = i.hom := by
  obtain ⟨a, ha⟩ := exists_map_eq_of_centralizer_essImage α hdom hY hY' i.hom
  obtain ⟨b, hb⟩ := exists_map_eq_of_centralizer_essImage α hdom hY' hY i.inv
  refine ⟨⟨a, b, (Center.forget _).map_injective ?_, (Center.forget _).map_injective ?_⟩, ha⟩
  · rw [Functor.map_comp, ha, hb, CategoryTheory.Functor.map_id]
    exact i.hom_inv_id
  · rw [Functor.map_comp, ha, hb, CategoryTheory.Functor.map_id]
    exact i.inv_hom_id

end Center

end CatLib.TensorCategory
