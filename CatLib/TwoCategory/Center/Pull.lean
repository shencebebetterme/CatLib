/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:49:43 +08:00
-/
module

public import CatLib.TwoCategory.Center.Twist

/-! # Changing indices in the 2-category of scalar compositors
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {I J S L M N G H K : Type*} [Monoid G] [Monoid H] [AddCommGroup K]
variable {X Y Z W : Twist I G K L}

variable (p : J → I) (r : H →* G) (q : L → M)

/-- Restriction at both indices and arrows, with a change of label. -/
def pullObj (X : Twist I G K L) : Twist J H K M where
  label := q X.label
  cell i j k a b := X.cell (p i) (p j) (p k) (r a) (r b)
  left _ _ _ := by rw [map_one, X.left]
  right _ _ _ := by rw [map_one, X.right]
  pentagon _ _ _ _ _ _ _ := by rw [map_mul, map_mul, X.pentagon]

/-- Restrict the comparison cells. -/
def pullMap (f : X ⟶ Y) : pullObj p r q X ⟶ pullObj p r q Y where
  point := congrArg q f.point
  cmp i j a := f.cmp (p i) (p j) (r a)
  unit _ := by rw [map_one, f.unit]
  square _ _ _ _ _ := by rw [map_mul]; exact f.square _ _ _ _ _

/-- Restrict a modification to the selected objects. -/
def pullChange {f g : X ⟶ Y} (s : f ⟶ g) :
    pullMap p r q f ⟶ pullMap p r q g :=
  ⟨fun i => s.app (p i), fun _ _ _ => s.natural _ _ _⟩

/-- Simultaneous pullback is a pseudofunctor with identity comparisons. -/
def pull : Twist I G K L ⥤ᵖ Twist J H K M where
  obj := pullObj p r q
  map := pullMap p r q
  map₂ := pullChange p r q
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := by
    simp
    apply Change.ext
    funext i
    exact (add_zero _).symm
  map₂_whisker_right _ _ := by
    simp
    apply Change.ext
    funext i
    exact (add_zero _).symm
  map₂_associator _ _ _ := by
    simp only [Iso.refl_hom, Category.id_comp,
      id_whiskerRight, Strict.associator_eqToIso, eqToIso.hom]
    apply Change.ext
    funext i
    simp [pullChange]
    rfl
  map₂_left_unitor _ := by
    simp only [Iso.refl_hom, Category.id_comp,
      id_whiskerRight, Strict.leftUnitor_eqToIso, eqToIso.hom]
    apply Change.ext
    funext i
    simp [pullChange]
  map₂_right_unitor _ := by
    simp only [Iso.refl_hom, Category.id_comp,
      whiskerLeft_id, Strict.rightUnitor_eqToIso, eqToIso.hom]
    apply Change.ext
    funext i
    simp [pullChange]

end CatLib.TwoCategory.HigherCenter
