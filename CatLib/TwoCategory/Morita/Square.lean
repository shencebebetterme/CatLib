/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:53:52 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Embedding
public import CatLib.TwoCategory.Condensation.Splitting
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-! # Descent of modifications through a condensation

The square for a composite `f ≫ g` compares the transports of the
two endpoint components to its middle object. A split identity lets
us recover the middle component from this test.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita
open CategoryTheory Bicategory Pseudofunctor StrongTrans
universe w v u w' v' u'
variable {B : Type u} [Bicategory.{w,v} B] {D : Type u'} [Bicategory.{w',v'} D]
    {F H : B ⥤ᵖ D} {η θ : F ⟶ H} {G X Y Z : B}

/-- The modification square at `f` for given endpoint 2-cells. -/
def Square (f : X ⟶ Y) (x : η.app X ⟶ θ.app X) (y : η.app Y ⟶ θ.app Y) : Prop :=
  F.map f ◁ y ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ x ▷ H.map f

/-- Transport a component past the comparison of a pseudonatural transformation. -/
def forward (f : X ⟶ Y) (x : η.app X ⟶ θ.app X) :
    F.map f ≫ η.app Y ⟶ F.map f ≫ θ.app Y :=
  (η.naturality f).hom ≫ x ▷ H.map f ≫ (θ.naturality f).inv

/-- Transport a component in the other direction. -/
def backward (f : X ⟶ Y) (y : η.app Y ⟶ θ.app Y) :
    η.app X ≫ H.map f ⟶ θ.app X ≫ H.map f :=
  (η.naturality f).inv ≫ F.map f ◁ y ≫ (θ.naturality f).hom

theorem square_iff_forward (f : X ⟶ Y) (x : η.app X ⟶ θ.app X) (y : η.app Y ⟶ θ.app Y) :
    Square f x y ↔ F.map f ◁ y = forward f x := by
  unfold Square forward
  rw [← Category.assoc (η.naturality f).hom, Iso.eq_comp_inv]

theorem square_iff_backward (f : X ⟶ Y) (x : η.app X ⟶ θ.app X) (y : η.app Y ⟶ θ.app Y) :
    Square f x y ↔ backward f y = x ▷ H.map f := by
  unfold Square backward
  rw [Iso.inv_comp_eq]

/-- The square at a composite is exactly compatibility of the two
transported components on the middle hom category. -/
theorem square_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) (x : η.app X ⟶ θ.app X)
    (z : η.app Z ⟶ θ.app Z) :
    Square (f ≫ g) x z ↔ F.map f ◁ backward g z =
      (α_ _ _ _).inv ≫ forward f x ▷ H.map g ≫ (α_ _ _ _).hom := by
  unfold Square forward backward
  rw [← cancel_mono (θ.app X ◁ (H.mapComp f g).hom), Category.assoc,
    θ.naturality_comp, Category.assoc, ← whisker_exchange, η.naturality_comp_assoc]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc]
  simp only [cancel_epi]
  rw [← associator_naturality_left]
  simp only [← Category.assoc, cancel_mono]
  conv_rhs =>
    rw [← cancel_epi (F.map f ◁ (η.naturality g).hom),
        ← cancel_mono ((α_ (F.map f) (θ.app Y) (H.map g)).inv ≫ (θ.naturality f).hom ▷ H.map g)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight, Category.comp_id]

/-- Recover a cell from its right whiskering by the return leg. -/
def retractRight {A R U : D} (c : Condensation R U) {p q : A ⟶ U}
    (v : p ≫ c.g ⟶ q ≫ c.g) : p ⟶ q :=
  𝟙 p ⊗≫ p ◁ c.retraction.i ⊗≫ v ▷ c.f ⊗≫ q ◁ c.retraction.r ⊗≫ 𝟙 q

theorem recover {A R U V : D} (c : Condensation R U) {p q : A ⟶ U}
    (v : p ≫ c.g ⟶ q ≫ c.g) (a : V ⟶ A) (u : a ≫ p ⟶ a ≫ q)
    (e : a ◁ v = (α_ _ _ _).inv ≫ u ▷ c.g ≫ (α_ _ _ _).hom) :
    a ◁ retractRight c v = u := by
  calc
    _ = 𝟙 _ ⊗≫ (a ≫ p) ◁ c.retraction.i ⊗≫ (a ◁ v) ▷ c.f ⊗≫
          (a ≫ q) ◁ c.retraction.r ⊗≫ 𝟙 _ := by unfold retractRight; bicategory
    _ = retractRight c (u ▷ c.g) := by rw [e]; unfold retractRight; bicategory
    _ = u := c.recover_whiskerRight u

/-- If a square commutes after precomposition by the forward leg, and
the square for that leg commutes, then the square itself commutes. -/
theorem cancel_square (c : Condensation G X) (g : X ⟶ Y)
    {t : η.app G ⟶ θ.app G} {x : η.app X ⟶ θ.app X} {y : η.app Y ⟶ θ.app Y}
    (e : Square c.f t x) (d : Square (c.f ≫ g) t y) : Square g x y := by
  rw [square_iff_forward] at e
  rw [square_comp_iff, ← e] at d
  rw [square_iff_backward]
  apply (c.map F).whiskerLeft_injective
  change F.map c.f ◁ backward g y = F.map c.f ◁ (x ▷ H.map g)
  rw [d]
  bicategory

end CatLib.TwoCategory.Morita
