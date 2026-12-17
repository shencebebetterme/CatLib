/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:08:38 +08:00
-/
module

public import CatLib.TwoCategory.Biequivalence
public import CatLib.TwoCategory.StrictTarget
public import CatLib.TwoCategory.Yoneda
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-! # Strictification by the bicategorical Yoneda embedding

The full image of the representables in `Bᵒᵖ ⥤ᵖ Cat` has the original
objects. Its arrows are strong transformations and its cells modifications.
Local equivalence follows from Yoneda. Strictness comes from the target.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Pseudofunctor StrongTrans
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Image
variable {B C : Type*} [Bicategory B] [Bicategory C] (F : Pseudofunctor B C)
local notation "I" => InducedBicategory _ F.obj

/-- Regard an object as an object of the full image, retaining its label. -/
abbrev obj (X : B) : I := X

/-- The hom categories of the full image are copies of those of the target. -/
def onHom (X Y : B) : (F.obj X ⟶ F.obj Y) ⥤ (obj F X ⟶ obj F Y) where
  obj f := InducedBicategory.mkHom f
  map u := InducedBicategory.mkHom₂ u
  map_id _ := rfl
  map_comp _ _ := rfl

instance (X Y : B) : (onHom F X Y).IsEquivalence where
  faithful := ⟨fun h => congrArg (fun u => u.hom) h⟩
  full := ⟨fun u => ⟨u.hom, rfl⟩⟩
  essSurj := ⟨fun f => ⟨f.hom, ⟨Iso.refl f⟩⟩⟩

/-- Corestrict a pseudofunctor to the bicategory induced by its object function. -/
def factor : Pseudofunctor B (I) where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (obj F)
    (fun X Y => F.mapFunctor X Y ⋙ onHom F X Y)
  mapId X := InducedBicategory.isoMk (F.mapId X)
  mapComp f g := InducedBicategory.isoMk (F.mapComp f g)
  map₂_whisker_left f _ _ u := InducedBicategory.hom₂_ext (F.map₂_whisker_left f u)
  map₂_whisker_right u g := InducedBicategory.hom₂_ext (F.map₂_whisker_right u g)
  map₂_associator f g h := InducedBicategory.hom₂_ext (F.map₂_associator f g h)
  map₂_left_unitor f := InducedBicategory.hom₂_ext (F.map₂_left_unitor f)
  map₂_right_unitor f := InducedBicategory.hom₂_ext (F.map₂_right_unitor f)

/-- A local equivalence is a biequivalence onto its full image. -/
theorem factor_isBiequivalence (h : ∀ X Y, (F.mapFunctor X Y).IsEquivalence) :
    IsBiequivalence (factor F) where
  onHom X Y := by
    let := h X Y
    exact inferInstanceAs (F.mapFunctor X Y ⋙ onHom F X Y).IsEquivalence
  onObjects Y := ⟨Y, ⟨Bicategory.Equivalence.id Y⟩⟩

end Image

universe w v u
variable (B : Type u) [Bicategory.{w,v} B]

/-- The full image of the representable pseudofunctors on `B`. -/
abbrev Strictification :=
  InducedBicategory (Pseudofunctor Bᵒᵖ Cat.{w,v}) (Bicategory.yoneda (B := B)).obj

/-- The associators and both unitors of the Yoneda model are transports by equality. -/
theorem strictification_strict : Bicategory.Strict (Strictification B) := inferInstance

/-- Every bicategory is biequivalent to a strict 2-category. The comparison
sends `f : X ⟶ Y` to postcomposition by `f` on the representables. -/
def strictification : Biequivalence B (Strictification B) where
  functor := Image.factor Bicategory.yoneda
  isBiequivalence := Image.factor_isBiequivalence _ Yoneda.locallyEquivalent

end CatLib.TwoCategory
