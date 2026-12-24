/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:57:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Realization

/-! # Coloured Artin braids on bracketed words

The arrows are the actual elements of the braid groups which carry
the prescribed labels. All such arrows admit structural expressions.
Forgetting the colours and the brackets is faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
  StringDiagram StringDiagram.Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- A word of colours with a chosen parenthesization. -/
structure FreeBraided (I : Type*) where
  word : Boundary I

namespace FreeBraided
variable {I : Type*} {X Y Z W : FreeBraided I}

/-- Morphisms are braids that transport the labels. -/
instance category : Category (FreeBraided I) where
  Hom A B := {f : A.word.strands ⟶ B.word.strands //
    (Braid.evaluate I).map f A.word.labels = B.word.labels}
  id A := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by rw [(Braid.evaluate I).map_comp, types_comp_apply,
    f.property, g.property]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

variable (I) in
/-- Forget all labels and all brackets. -/
def forget : FreeBraided I ⥤ Braid where
  obj X := X.word.strands
  map f := f.val

instance : (forget I).Faithful where
  map_injective := Subtype.ext

/-- The arrow of a structural path, using the braid it traces. -/
def ofPath {a b : Boundary I} (p : StructuralPath I a b) :
    (⟨a⟩ : FreeBraided I) ⟶ ⟨b⟩ :=
  ⟨p.underlying, p.carries_labels⟩

theorem ofPath_eq {a b : Boundary I} (p q : StructuralPath I a b) :
    ofPath p = ofPath q ↔ p.braid = q.braid :=
  ⟨fun h => (p.braid_iff q).mpr (congrArg Subtype.val h),
    fun h => Subtype.ext ((p.braid_iff q).mp h)⟩

/-- Every coloured braid is a composite of structural maps. -/
theorem generated (f : X ⟶ Y) : ∃ p : StructuralPath I X.word Y.word, ofPath p = f := by
  obtain ⟨p, hp⟩ := (Braid.realization_iff X.word Y.word f.val).mpr f.property
  exact ⟨p, Subtype.ext hp⟩

/-- Lift an isomorphism along the forgetful functor by checking the labels
in only one direction. -/
def liftIso (e : X.word.strands ≅ Y.word.strands)
    (h : (Braid.evaluate I).map e.hom X.word.labels = Y.word.labels) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← h, ← types_comp_apply, ← (Braid.evaluate I).map_comp, Iso.hom_inv_id,
      (Braid.evaluate I).map_id, types_id_apply]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

instance (f : X ⟶ Y) : IsIso f := (liftIso (asIso f.val) f.property).isIso_hom

/-- Juxtaposition of labelled braids. -/
def tensor (A B : FreeBraided I) : FreeBraided I := ⟨A.word ⋆ᵇ B.word⟩

def tensorMap (f : W ⟶ X) (g : Y ⟶ Z) : tensor W Y ⟶ tensor X Z :=
  ⟨f.val ⊗ₘ g.val, by
    change (Braid.evaluate I).map _ (μ (Braid.evaluate I) W.word.strands Y.word.strands (W.word.labels, Y.word.labels)) =
      μ (Braid.evaluate I) X.word.strands Z.word.strands (X.word.labels, Z.word.labels)
    rw [Braid.map_tuple, f.property, g.property]⟩

instance monoidalStruct : MonoidalCategoryStruct (FreeBraided I) where
  tensorObj := tensor
  tensorUnit := ⟨.empty⟩
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f X := tensorMap f (𝟙 X)
  associator X Y Z := liftIso (α_ X.word.strands Y.word.strands Z.word.strands)
    (StructuralPath.assoc X.word Y.word Z.word).carries_labels
  leftUnitor X := liftIso (λ_ X.word.strands) (StructuralPath.left X.word).carries_labels
  rightUnitor X := liftIso (ρ_ X.word.strands) (by
    have e := (StructuralPath.right X.word).carries_labels
    rw [StructuralPath.underlying, StructuralPath.iso_right] at e
    exact e)

instance monoidal : MonoidalCategory (FreeBraided I) where
  tensorHom_def f g := Subtype.ext (tensorHom_def f.val g.val)
  id_tensorHom_id X Y := Subtype.ext (id_tensorHom_id X.word.strands Y.word.strands)
  tensorHom_comp_tensorHom f g h k :=
    Subtype.ext (tensorHom_comp_tensorHom f.val g.val h.val k.val)
  whiskerLeft_id X Y := Subtype.ext (id_tensorHom_id X.word.strands Y.word.strands)
  id_whiskerRight X Y := Subtype.ext (id_tensorHom_id X.word.strands Y.word.strands)
  associator_naturality f g h := Subtype.ext (associator_naturality f.val g.val h.val)
  leftUnitor_naturality f := Subtype.ext (leftUnitor_naturality f.val)
  rightUnitor_naturality f := Subtype.ext (rightUnitor_naturality f.val)
  pentagon W X Y Z := Subtype.ext (pentagon W.word.strands X.word.strands Y.word.strands Z.word.strands)
  triangle X Y := Subtype.ext (triangle X.word.strands Y.word.strands)

instance braided : BraidedCategory (FreeBraided I) where
  braiding X Y := liftIso (β_ X.word.strands Y.word.strands)
    (StructuralPath.swap X.word Y.word).carries_labels
  braiding_naturality_left f Z := Subtype.ext (braiding_naturality_left f.val Z.word.strands)
  braiding_naturality_right X _ _ f := Subtype.ext (braiding_naturality_right X.word.strands f.val)
  hexagon_forward X Y Z := Subtype.ext (hexagon_forward X.word.strands Y.word.strands Z.word.strands)
  hexagon_reverse X Y Z := Subtype.ext (hexagon_reverse X.word.strands Y.word.strands Z.word.strands)

/-- The free generator of a given colour. -/
def generator (i : I) : FreeBraided I := ⟨.wire i⟩

end FreeBraided
end CatLib
