/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:09:26 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Symmetry
public import CatLib.TwoCategory.Biequivalence

/-! # Strict braided biequivalences of Gray monoids

Compare the two crossing maps after identifying the tensor products,
then compare the naturality and hexagon isomorphisms as dependent terms.
In the locally ordered case the latter comparisons follow by thinness.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
open Bicategory.Prod
set_option backward.isDefEq.respectTransparency false

namespace Thin
variable {A B : Type*} [Bicategory A] [Bicategory B] [Strict A] [Strict B]
    {G : MonoidStructure A} {H : MonoidStructure B}

/-- Apply a pseudofunctor in both tensor slots. -/
def imageTensor (F : A ⥤ᵖ B) (H : MonoidStructure B) : A × A ⥤ᵖ B :=
  (pair ((fst A A).toPseudofunctor.comp F)
    ((snd A A).toPseudofunctor.comp F)).comp H.tensor

/-- Strict preservation of tensor, unit and crossing. The tensor equation
compares the pseudofunctors on all cells and their composition data. -/
structure StrictBraided (F : A ⥤ᵖ B) (b : Braiding G) (c : Braiding H) : Prop where
  /-- The tensor unit is preserved on the nose. -/
  unit : F.obj G.unit = H.unit
  /-- The tensor pseudofunctors commute. -/
  tensor : G.tensor.comp F = imageTensor F H
  /-- The crossing square commutes after identifying the tensor products. -/
  crossing (X Y : A) :
    F.map (b.braid.atPair X Y) ≫
      eqToHom (congrArg (fun K : A × A ⥤ᵖ B => K.obj (Y,X)) tensor) =
    eqToHom (congrArg (fun K : A × A ⥤ᵖ B => K.obj (X,Y)) tensor) ≫
      c.braid.atPair (F.obj X) (F.obj Y)

variable {F : A ⥤ᵖ B} {b : Braiding G} {c : Braiding H}
    [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]

omit [Strict B] in
private theorem uniqueCell {X Y X' Y' : B} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (u : f ≅ g) (v : f' ≅ g') (hx : X = X') (hy : Y = Y') : HEq u v := by
  subst X' Y'
  obtain rfl : f = f' := Subsingleton.elim _ _
  obtain rfl : g = g' := Subsingleton.elim _ _
  exact heq_of_eq (Iso.ext (Subsingleton.elim _ _))

namespace StrictBraided
variable (h : StrictBraided F b c)
include h

omit [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)] in
theorem tensor_obj (X Y : A) : F.obj (G.obj X Y) = H.obj (F.obj X) (F.obj Y) :=
  congrArg (fun K : A × A ⥤ᵖ B => K.obj (X,Y)) h.tensor

/-- The image of the pseudonaturality square is the square for the images. -/
theorem slide {X Y X' Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq (F.map₂Iso (b.braid.slide f g)) (c.braid.slide (F.map f) (F.map g)) :=
  uniqueCell _ _ (h.tensor_obj X Y) (h.tensor_obj Y' X')

/-- Both ways of splitting the second strand give the same 2-cell. -/
theorem hexagonR (X Y Z : A) :
    HEq (F.map₂Iso (b.hex.R X Y Z)) (c.hex.R (F.obj X) (F.obj Y) (F.obj Z)) :=
  uniqueCell _ _ (by rw [h.tensor_obj, h.tensor_obj]) (by rw [h.tensor_obj, h.tensor_obj])

/-- Both ways of splitting the first strand give the same 2-cell. -/
theorem hexagonS (X Y Z : A) :
    HEq (F.map₂Iso (b.hex.S X Y Z)) (c.hex.S (F.obj X) (F.obj Y) (F.obj Z)) :=
  uniqueCell _ _ (by rw [h.tensor_obj, h.tensor_obj]) (by rw [h.tensor_obj, h.tensor_obj])

/-- A strict braided map into a thin Gray monoid also preserves the
contraction of the double crossing. -/
theorem contraction (s : Symmetry b) (t : Symmetry c) (X Y : A) :
    HEq (F.map₂Iso (s.contraction.cell X Y)) (t.contraction.cell (F.obj X) (F.obj Y)) :=
  uniqueCell _ _ (h.tensor_obj X Y) (h.tensor_obj X Y)

end StrictBraided
end Thin


variable {A B : Type*} [Bicategory A] [Bicategory B] [Strict A] [Strict B]
    {G : MonoidStructure A} {H : MonoidStructure B}

/-- A biequivalence strict on units, composition and tensor, preserving
both the crossing and its two-dimensional structure. -/
structure StrictBraidedEquivalence (b : Braiding G) (c : Braiding H) where
  equiv : Biequivalence A B
  mapId (X : A) : IsIdentity (equiv.functor.mapId X)
  mapComp {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) : IsIdentity (equiv.functor.mapComp f g)
  monoidal : Thin.StrictBraided equiv.functor b c
  slide {X Y X' Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq (equiv.functor.map₂Iso (b.braid.slide f g))
      (c.braid.slide (equiv.functor.map f) (equiv.functor.map g))
  hexagonR (X Y Z : A) : HEq (equiv.functor.map₂Iso (b.hex.R X Y Z))
    (c.hex.R (equiv.functor.obj X) (equiv.functor.obj Y) (equiv.functor.obj Z))
  hexagonS (X Y Z : A) : HEq (equiv.functor.map₂Iso (b.hex.S X Y Z))
    (c.hex.S (equiv.functor.obj X) (equiv.functor.obj Y) (equiv.functor.obj Z))

/-- For thin targets, preservation of the tensor and crossing suffices. -/
def Thin.bundle [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]
    {b : Braiding G} {c : Braiding H} (F : Biequivalence A B)
    (h : StrictBraided F.functor b c) : StrictBraidedEquivalence b c where
  equiv := F
  mapId _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  mapComp _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  monoidal := h
  slide := h.slide
  hexagonR := h.hexagonR
  hexagonS := h.hexagonS

end CatLib.TwoCategory.Gray
